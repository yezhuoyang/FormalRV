import FormalRV.QParamPPM.CczTeleport.And.AndCapsule
import FormalRV.QParamPPM.CczTeleport.Invis

/-!
# The AND cell against data observables

The cell's junk reads no data: against an observable that is trivial on the sites, the records
and the blocks' wires, `andJunk s` has weight `1/2` for each readout `s` of the target
(`trace_andJunk`), and `andJunkA` is invisible (`invis_andJunkA`).

`and_observable`: on every input clean on the cell's pool, for every such observable, the cell is
the measured reset of the target (`resetWire`: measure it, flip it when it reads `1`) followed by
`CCX`.  The readout of the target is correlated with the data when the target is entangled, so
this is a statement about observables.  `and_clean_observable`: on a clean target the cell is
`CCX`.
-/

set_option autoImplicit false

namespace FormalRV.QParamPPM.CczTeleport

open Matrix
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamPPM.MeasureResetCore FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamPPM.QuarterRotEncapsulation
open FormalRV.QParamPPM.GenericQuarterChannel
open FormalRV.Compile.Passes.Fusion
open FormalRV.Descent.Passes (Invis invis_c_eval Invis.comp invis_id)
open FormalRV.Shor.ProgramAdapters.BaseComCPTP (ComOK)

variable {dim : Nat}

/-! ## Records, resets and clears against an observable -/

theorem trace_writes {O : Square dim} : ∀ (L : List MeasItem) (o : Outs L),
    (∀ r ∈ recsOf L, r < dim ∧ CommutesAt O r) → ∀ Z : DensityMat dim,
      (O * writes L o Z).trace = (O * Z).trace
  | [], _, _, _ => rfl
  | x :: L, o, h, Z => by
      have hx := h x.2 ((mem_recsOf_cons x L _).mpr (Or.inl rfl))
      simp only [writes]
      rw [trace_writes L o.2 (fun r hr ↦ h r ((mem_recsOf_cons x L r).mpr (Or.inr hr))),
        trace_flip hx.1 hx.2]

theorem comOK_resetAll : ∀ L : List (Nat × Nat), (∀ p ∈ L, p.1 < dim ∧ p.2 < dim) →
    ComOK (resetAll L : BaseCom dim)
  | [], _ => .cskip
  | p :: L, h =>
      .useq (comOK_mzInto (h p List.mem_cons_self).1 (h p List.mem_cons_self).2)
        (comOK_resetAll L (fun q hq ↦ h q (List.mem_cons_of_mem _ hq)))

theorem comOK_cleanAll : ∀ L : List Nat, (∀ r ∈ L, r < dim) → ComOK (cleanAll L : BaseCom dim)
  | [], _ => .cskip
  | r :: L, h =>
      .useq (comOK_clean1 (h r List.mem_cons_self))
        (comOK_cleanAll L (fun q hq ↦ h q (List.mem_cons_of_mem _ hq)))

theorem cleanAll_fresh {w : Nat} : ∀ L : List Nat, w ∉ L → ComFresh w (cleanAll L : BaseCom dim)
  | [], _ => trivial
  | r :: L, h => by
      have h1 : w ≠ r := fun e ↦ h (e ▸ List.mem_cons_self)
      refine ⟨?_, cleanAll_fresh L (fun h' ↦ h (List.mem_cons_of_mem _ h'))⟩
      simp only [ComFresh, BaseUCom.X, BaseUCom.is_fresh, and_true]
      exact ⟨h1, h1⟩

/-- **Every record is `0` after the clear**, on every input. -/
theorem cleanAll_lands : ∀ L : List Nat, L.Nodup → (∀ r ∈ L, r < dim) → ∀ σ : DensityMat dim,
    ∀ r ∈ L, SuppAt dim r false (c_eval (cleanAll L) σ)
  | [], _, _, _, r, hr => by simp at hr
  | q :: L, hnd, hlt, σ, r, hr => by
      have hnd' := List.nodup_cons.mp hnd
      simp only [cleanAll, c_eval_useq]
      rcases List.mem_cons.mp hr with rfl | hrL
      · exact suppAt_c_eval_of_fresh (hlt r List.mem_cons_self) _ (cleanAll_fresh L hnd'.1)
          (cleanOne_lands (hlt r List.mem_cons_self) σ)
      · exact cleanAll_lands L hnd'.2 (fun a ha ↦ hlt a (List.mem_cons_of_mem _ ha)) _ r hrL

/-! ## The weights -/

theorem sgn_norm (b : Bool) : sgn b * star (sgn b) = 1 := by cases b <;> simp [sgn]

theorem andC4_norm (m0 m1 m2 m3 m4 : Bool) :
    andC4 m0 m1 m2 m3 m4 * star (andC4 m0 m1 m2 m3 m4) = 1 / 16 := by
  cases m0 <;> cases m1 <;> cases m2 <;> cases m3 <;> cases m4 <;>
    simp [andC4, andC1, sgn, Complex.ext_iff] <;> norm_num

theorem andSign_norm (k1 c1 m5 m6 m7 m8 m9 m10 m11 : Bool) :
    andSign k1 c1 m5 m6 m7 m8 m9 m10 m11 * star (andSign k1 c1 m5 m6 m7 m8 m9 m10 m11) = 1 := by
  simp only [andSign, star_mul']
  have h := sgn_norm
  calc _ = (sgn (m11 && xor (andEx c1 m5 m6 m10) m10) *
        star (sgn (m11 && xor (andEx c1 m5 m6 m10) m10))) *
        (sgn (m9 && andEx c1 m5 m6 m10) * star (sgn (m9 && andEx c1 m5 m6 m10))) *
        (sgn (m8 && m6) * star (sgn (m8 && m6))) * (sgn (m7 && m5) * star (sgn (m7 && m5))) *
        (sgn ((m5 && m6) && k1) * star (sgn ((m5 && m6) && k1))) := by ring
    _ = 1 := by rw [h, h, h, h, h]; norm_num

theorem andCw_norm (m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 : Bool) :
    andCw m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 *
      star (andCw m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11) = 1 / 262144 := by
  have h8 : ((Real.sqrt 8 : ℝ) : ℂ)⁻¹ * star (((Real.sqrt 8 : ℝ) : ℂ)⁻¹) = 1 / 8 := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by norm_num)]
    norm_num
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = 1 / 2 := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by norm_num)]
    norm_num
  have h4 := andC4_norm m0 m1 m2 m3 m4
  have hs := andSign_norm (andK1 m0 m1 m2) (andC1 m0 m1 m3 m4) m5 m6 m7 m8 m9 m10 m11
  have hh : (1 / 2 : ℂ) * star (1 / 2 : ℂ) = 1 / 4 := by
    rw [Complex.star_def, map_div₀, map_one, map_ofNat]; norm_num
  have he : (1 / 8 : ℂ) * star (1 / 8 : ℂ) = 1 / 64 := by
    rw [Complex.star_def, map_div₀, map_one, map_ofNat]; norm_num
  simp only [andCw, star_mul']
  set a := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  set b := ((Real.sqrt 8 : ℝ) : ℂ)⁻¹
  set c := andC4 m0 m1 m2 m3 m4
  set d := andSign (andK1 m0 m1 m2) (andC1 m0 m1 m3 m4) m5 m6 m7 m8 m9 m10 m11
  calc _ = (a * star a) * (a * star a) * (a * star a) * (b * star b) * (c * star c) *
        ((1 / 2 : ℂ) * star (1 / 2 : ℂ)) * ((1 / 8 : ℂ) * star (1 / 8 : ℂ)) * (d * star d) := by
        ring
    _ = 1 / 262144 := by rw [h2, h8, h4, hh, he, hs]; norm_num

/-! ## The junk against a data observable -/

theorem invis_andGo {D : Nat} {J5 J6 : DensityMat dim → DensityMat dim} (h5 : Invis D J5)
    (h6 : Invis D J6) (b5 b6 : Bool) : Invis D (andGo J5 J6 b5 b6) := by
  have g1 : Invis D (if b5 then J5 ∘ id else id) := by
    split
    · exact h5.comp invis_id
    · exact invis_id
  unfold andGo; split
  · exact h6.comp g1
  · exact g1

/-- The outcome of the `k`-th measurement of a branch. -/
def outAt : (L : List MeasItem) → Outs L → Nat → Bool
  | [], _, _ => false
  | _ :: _, o, 0 => o.1
  | _ :: L, o, k + 1 => outAt L o.2 k

theorem card_outs : ∀ L : List MeasItem, Fintype.card (Outs L) = 2 ^ L.length
  | [] => rfl
  | _ :: L => by
      show Fintype.card (Bool × Outs L) = _
      rw [Fintype.card_prod, Fintype.card_bool, card_outs L, List.length_cons, pow_succ, mul_comm]

/-- Half of the branches have a given outcome of a given measurement. -/
theorem sum_outs_at (c : ℂ) (s : Bool) : ∀ (L : List MeasItem) (k : Nat), k < L.length →
    (∑ o : Outs L, if outAt L o k = s then c else 0) = 2 ^ (L.length - 1) * c
  | [], _, h => by simp at h
  | _ :: L, 0, _ => by
      show (∑ o : Bool × Outs L, if o.1 = s then c else 0) = _
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      cases s <;> simp [Finset.sum_const, Finset.card_univ, card_outs]
  | _ :: L, k + 1, h => by
      have hk : k < L.length := by simpa using h
      have e : L.length - 1 + 1 = L.length := by omega
      show (∑ o : Bool × Outs L, if outAt L o.2 k = s then c else 0) = _
      rw [Fintype.sum_prod_type, Fintype.sum_bool, sum_outs_at c s L k hk, List.length_cons,
        Nat.add_sub_cancel]
      conv_rhs => rw [← e, pow_succ]
      ring

section template

variable (W : Fin 9 → Fin dim) (rr : Fin 6 → Nat) (M : Nat) (R : Fin 12 → Nat)
  (Fa Fb Ft Fx B5 B6 : BaseCom dim)

/-- The number of branches with a given readout of the target. -/
theorem and_count (s : Bool) (c : ℂ) :
    (∑ o : Outs (andMeasL W R), if andBits W R o 9 = s then c else 0) = 2048 * c := by
  have h := sum_outs_at c s (andMeasL W R) 9 (by simp [andMeasL])
  have e : (2 : ℂ) ^ ((andMeasL W R).length - 1) = 2048 := by
    simp [andMeasL]; norm_num
  rw [e] at h
  exact h

/-- The sites and the records lie above the data. -/
structure AndAbove (D : Nat) (W : Fin 9 → Fin dim) (rr : Fin 6 → Nat) (R : Fin 12 → Nat) :
    Prop where
  site : ∀ k : Fin 9, k ≠ 0 → k ≠ 1 → k ≠ 2 → D ≤ (W k : Nat)
  rr_ge : ∀ i, D ≤ rr i
  R_ge : ∀ j, D ≤ R j

/-- One branch of the junk against a data observable: weight `2⁻¹²`. -/
theorem trace_andJunkAt {D : Nat} {J5 J6 : DensityMat dim → DensityMat dim}
    (hw : AndWires dim W rr M R) (ha : AndAbove D W rr R) (h5 : Invis D J5) (h6 : Invis D J6)
    {O : Square dim} (hO : ∀ w, D ≤ w → CommutesAt O w) (o : Outs (andMeasL W R))
    (X : DensityMat dim) :
    (O * andJunkAt W rr R J5 J6 o X).trace = (1 / 4096 : ℂ) * (O * X).trace := by
  have nn : ∀ i j : Fin 9, i ≠ j → (W i : Nat) ≠ W j := fun i j h e ↦ h (hw.hW (Fin.ext e))
  have hOs : ∀ k : Fin 9, k ≠ 0 → k ≠ 1 → k ≠ 2 → CommutesAt O (W k) := fun k h0 h1 h2 ↦
    hO _ (ha.site k h0 h1 h2)
  -- the reset after the clear, on any input
  set Y := c_eval (resetAll (andResetL W rr)) (c_eval (cleanAll (List.ofFn rr)) X) with hY
  have hlt : ∀ p ∈ andResetL W rr, p.1 < dim ∧ p.2 < dim := by
    intro p hp
    simp only [andResetL, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨(W _).isLt, hw.rr_lt _⟩
  have hYX : (O * Y).trace = (O * X).trace := by
    have i1 : Invis D (c_eval (resetAll (andResetL W rr)) : DensityMat dim → DensityMat dim) :=
      invis_c_eval (comOK_resetAll _ hlt) (fun w hw' ↦ resetAll_fresh _ (fun p hp ↦ by
        simp only [andResetL, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨Nat.ne_of_lt (lt_of_lt_of_le hw' (ha.site _ (by decide) (by decide)
            (by decide))), Nat.ne_of_lt (lt_of_lt_of_le hw' (ha.rr_ge _))⟩))
    have i2 : Invis D (c_eval (cleanAll (List.ofFn rr)) : DensityMat dim → DensityMat dim) :=
      invis_c_eval (comOK_cleanAll _ (fun r hr ↦ by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr; exact hw.rr_lt i))
        (fun w hw' ↦ cleanAll_fresh _ (fun hr ↦ by
          obtain ⟨i, e⟩ := List.mem_ofFn.mp hr
          have := ha.rr_ge i
          omega))
    exact (i1.comp i2) O hO X
  have hYs : ∀ p ∈ andResetL W rr, SuppAt dim p.1 false Y :=
    resetAll_lands _ (by simp [andResetL, Fin.val_inj, hw.hW.eq_iff])
      (by simp [andResetL, hw.hrr.eq_iff])
      (fun p hp q hq ↦ by
        simp only [andResetL, List.mem_cons, List.not_mem_nil, or_false] at hp hq
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
          rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> exact (hw.rr_W _ _).symm)
      hlt _ (fun p hp ↦ cleanAll_lands _ (List.nodup_ofFn.mpr hw.hrr)
        (fun r hr ↦ by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr; exact hw.rr_lt i) X p.2 (by
          simp only [andResetL, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> exact List.mem_ofFn.mpr ⟨_, rfl⟩))
  -- the records written
  set Wt := writes (andMeasL W R) o Y with hWt
  have hYsite : ∀ k : Fin 9, k ≠ 0 → k ≠ 1 → k ≠ 2 → SuppAt dim (W k) false Y := by
    intro k h0 h1 h2
    fin_cases k
    · exact absurd rfl h0
    · exact absurd rfl h1
    · exact absurd rfl h2
    · exact hYs ((W 3 : Nat), rr 0) (by simp [andResetL])
    · exact hYs ((W 4 : Nat), rr 1) (by simp [andResetL])
    · exact hYs ((W 5 : Nat), rr 2) (by simp [andResetL])
    · exact hYs ((W 6 : Nat), rr 3) (by simp [andResetL])
    · exact hYs ((W 7 : Nat), rr 4) (by simp [andResetL])
    · exact hYs ((W 8 : Nat), rr 5) (by simp [andResetL])
  have hWs : ∀ k : Fin 9, k ≠ 0 → k ≠ 1 → k ≠ 2 → SuppAt dim (W k) false Wt := by
    intro k h0 h1 h2
    refine writes_other _ o (fun hr ↦ ?_) (hYsite k h0 h1 h2)
    obtain ⟨j, e⟩ := exists_of_mem_recs W R hr
    exact hw.R_W j k e.symm
  have hrecs : (O * Wt).trace = (O * Y).trace :=
    trace_writes _ o (fun r hr ↦ by
      obtain ⟨j, rfl⟩ := exists_of_mem_recs W R hr
      exact ⟨hw.R_lt j, hO _ (ha.R_ge j)⟩) Y
  have hs : ∀ b : Bool, (if b then (-1 : ℂ) else 1) * star (if b then (-1 : ℂ) else 1) = 1 := by
    intro b; cases b <;> simp
  have k : ∀ (q : Nat) (V : DensityMat dim), SuppAt dim q false V →
      pad_u dim q proj0 * V = V := by
    intro q V hV
    conv_lhs => rw [← suppAt_keep hV]
    show BaseUCom.proj q dim false * (BaseUCom.proj q dim false * V *
      BaseUCom.proj q dim false) = _
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, BaseUCom.proj_mul_proj, suppAt_keep hV]
  have c8 := hOs 8 (by decide) (by decide) (by decide)
  have c5 : CommutesAt (O * pad_u dim (W 8) proj0) (W 5) :=
    CommutesAt.mul (hOs 5 (by decide) (by decide) (by decide))
      (pad_commutesAt (nn 8 5 (by decide)) _)
  have c6 : CommutesAt (O * pad_u dim (W 8) proj0 * pad_u dim (W 5) proj0) (W 6) :=
    CommutesAt.mul (CommutesAt.mul (hOs 6 (by decide) (by decide) (by decide))
      (pad_commutesAt (nn 8 6 (by decide)) _)) (pad_commutesAt (nn 5 6 (by decide)) _)
  have c3 : CommutesAt (O * pad_u dim (W 8) proj0 * pad_u dim (W 5) proj0 *
      pad_u dim (W 6) proj0) (W 3) :=
    CommutesAt.mul (CommutesAt.mul (CommutesAt.mul (hOs 3 (by decide) (by decide) (by decide))
      (pad_commutesAt (nn 8 3 (by decide)) _)) (pad_commutesAt (nn 5 3 (by decide)) _))
      (pad_commutesAt (nn 6 3 (by decide)) _)
  have c4 : CommutesAt (O * pad_u dim (W 8) proj0 * pad_u dim (W 5) proj0 *
      pad_u dim (W 6) proj0 * pad_u dim (W 3) proj0) (W 4) :=
    CommutesAt.mul (CommutesAt.mul (CommutesAt.mul (CommutesAt.mul
      (hOs 4 (by decide) (by decide) (by decide)) (pad_commutesAt (nn 8 4 (by decide)) _))
      (pad_commutesAt (nn 5 4 (by decide)) _)) (pad_commutesAt (nn 6 4 (by decide)) _))
      (pad_commutesAt (nn 3 4 (by decide)) _)
  have c7 : CommutesAt (O * pad_u dim (W 8) proj0 * pad_u dim (W 5) proj0 *
      pad_u dim (W 6) proj0 * pad_u dim (W 3) proj0 * pad_u dim (W 4) proj0) (W 7) :=
    CommutesAt.mul (CommutesAt.mul (CommutesAt.mul (CommutesAt.mul (CommutesAt.mul
      (hOs 7 (by decide) (by decide) (by decide)) (pad_commutesAt (nn 8 7 (by decide)) _))
      (pad_commutesAt (nn 5 7 (by decide)) _)) (pad_commutesAt (nn 6 7 (by decide)) _))
      (pad_commutesAt (nn 3 7 (by decide)) _)) (pad_commutesAt (nn 4 7 (by decide)) _)
  have hanc : (O * conjBy (andAnco W R o) Wt).trace = 64 * (O * Wt).trace := by
    unfold andAnco andAnc
    rw [conjBy_mul, conjBy_mul, conjBy_mul, conjBy_mul, conjBy_mul,
      trace_conj_col c8 _ (hs _), trace_conj_col c5 _ (hs _), trace_conj_col c6 _ (hs _),
      trace_conj_col c3 _ (hs _), trace_conj_col c4 _ (hs _), trace_conj_col c7 _ (hs _)]
    simp only [Matrix.mul_assoc]
    rw [k _ _ (hWs 7 (by decide) (by decide) (by decide)),
      k _ _ (hWs 4 (by decide) (by decide) (by decide)),
      k _ _ (hWs 3 (by decide) (by decide) (by decide)),
      k _ _ (hWs 6 (by decide) (by decide) (by decide)),
      k _ _ (hWs 5 (by decide) (by decide) (by decide)),
      k _ _ (hWs 8 (by decide) (by decide) (by decide))]
    ring
  unfold andJunkAt
  rw [invis_andGo h5 h6 _ _ O hO, Matrix.mul_smul, trace_smul, smul_eq_mul, andCwo, andCw_norm,
    hanc, hrecs, hYX]
  ring

/-- **The cell's junk at one readout of the target has weight `1/2`** against a data
observable, on every input. -/
theorem trace_andJunk {D : Nat} {J5 J6 : DensityMat dim → DensityMat dim}
    (hw : AndWires dim W rr M R) (ha : AndAbove D W rr R) (h5 : Invis D J5) (h6 : Invis D J6)
    {O : Square dim} (hO : ∀ w, D ≤ w → CommutesAt O w) (s : Bool) (X : DensityMat dim) :
    (O * andJunk W rr R J5 J6 s X).trace = (1 / 2 : ℂ) * (O * X).trace := by
  unfold andJunk
  rw [Matrix.mul_sum, Matrix.trace_sum]
  have e : ∀ o : Outs (andMeasL W R),
      (O * if andBits W R o 9 = s then andJunkAt W rr R J5 J6 o X else 0).trace =
        if andBits W R o 9 = s then (1 / 4096 : ℂ) * (O * X).trace else 0 := by
    intro o
    split
    · exact trace_andJunkAt W rr M R hw ha h5 h6 hO o X
    · simp
  rw [Finset.sum_congr rfl fun o _ ↦ e o, and_count]
  ring

/-- **The cell's junk on a clean target is invisible to data observables.** -/
theorem invis_andJunkA {D : Nat} {J5 J6 : DensityMat dim → DensityMat dim}
    (hw : AndWires dim W rr M R) (ha : AndAbove D W rr R) (h5 : Invis D J5) (h6 : Invis D J6) :
    Invis D (andJunkA W rr R J5 J6) := by
  intro O hO X
  unfold andJunkA
  rw [Matrix.mul_sum, Matrix.trace_sum, Fintype.sum_bool, trace_andJunk W rr M R hw ha h5 h6 hO,
    trace_andJunk W rr M R hw ha h5 h6 hO]
  ring

end template

/-! ## The measured reset of the target -/

/-- Measure a wire and flip it when it reads `1`: the wire is discarded and left in `|0⟩`. -/
noncomputable def resetWire (t : Nat) : BaseCom dim :=
  Com.meas t (Com.embedU (BaseUCom.X t)) Com.cskip

/-- **The two rows of a wire are its measured reset**: the `X` readout of the wire, forgotten,
then the wire set to `|0⟩`, is the reset. -/
theorem rows_reset (t : Nat) (ρ : DensityMat dim) :
    (1 / 2 : ℂ) • ∑ s : Bool, conjBy (pad_u dim t (rowm s)) ρ = c_eval (resetWire t) ρ := by
  have hr : ∀ s, pad_u dim t (rowm s) =
      BaseUCom.proj t dim false + sgn s • (pad_u dim t σx * BaseUCom.proj t dim true) := by
    intro s
    rw [proj_false_eq_pad, proj_true_eq_pad, pad_u_mul_pad_u, ← pad_u_smul, ← pad_u_add]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> cases s <;>
      simp [rowm, proj0, proj1, σx, sgn]
  rw [resetWire, c_eval_meas_X, Fintype.sum_bool]
  simp only [conjBy, hr, sgn, if_true, Bool.false_eq_true, if_false, Matrix.conjTranspose_add,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_neg, BaseUCom.proj_conjTranspose,
    pad_u_conjTranspose, σx_conjTranspose, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc,
    Matrix.neg_mul, Matrix.mul_neg, one_smul, neg_smul, smul_add, smul_neg]
  module

section template

variable (W : Fin 9 → Fin dim) (rr : Fin 6 → Nat) (M : Nat) (R : Fin 12 → Nat)
  (Fa Fb Ft Fx B5 B6 : BaseCom dim)

/-- **The AND cell on any target, against data observables**: the target is discarded and set to
`|0⟩`, then `CCX(W 0, W 1 → W 2)`.  For every input clean on the cell's reset records, the parity
wire, its records and the blocks' wires, and every observable trivial from `D` on. -/
theorem and_observable {D : Nat} {J5 J6 : DensityMat dim → DensityMat dim}
    {WB5 WB6 WJ5 WJ6 : List Nat}
    (hw : AndWires dim W rr M R) (hb : AndBlocks W rr M R B5 B6 J5 J6 WB5 WB6 WJ5 WJ6)
    (hf : AndFrames W Fa Fb Ft Fx) (ha : AndAbove D W rr R) (h5 : Invis D J5) (h6 : Invis D J6)
    (ρ : DensityMat dim) (hρ : CleanOn dim (andPool rr M R ++ (WB5 ++ WB6)) ρ)
    (O : Square dim) (hO : ∀ w, D ≤ w → CommutesAt O w) :
    (O * c_eval (andCom W rr M R Fa Fb Ft Fx B5 B6) ρ).trace =
      (O * conjBy (ccxP (W 0) (W 1) (W 2)) (c_eval (resetWire (W 2)) ρ)).trace := by
  rw [and_channel W rr M R Fa Fb Ft Fx B5 B6 hw hb hf ρ hρ, ← rows_reset, Matrix.mul_sum,
    Matrix.trace_sum, Fintype.sum_bool, Fintype.sum_bool,
    trace_andJunk W rr M R hw ha h5 h6 hO, trace_andJunk W rr M R hw ha h5 h6 hO,
    conjBy_smul_arg, conjBy_add, ← conjBy_mul, ← conjBy_mul, Matrix.mul_smul, trace_smul,
    Matrix.mul_add, trace_add, smul_eq_mul]
  ring

/-- **The AND cell on a clean target, against data observables, is `CCX`.** -/
theorem and_clean_observable {D : Nat} {J5 J6 : DensityMat dim → DensityMat dim}
    {WB5 WB6 WJ5 WJ6 : List Nat}
    (hw : AndWires dim W rr M R) (hb : AndBlocks W rr M R B5 B6 J5 J6 WB5 WB6 WJ5 WJ6)
    (hf : AndFrames W Fa Fb Ft Fx) (ha : AndAbove D W rr R) (h5 : Invis D J5) (h6 : Invis D J6)
    (ρ : DensityMat dim) (hρ : CleanOn dim (andPool rr M R ++ (WB5 ++ WB6)) ρ)
    (hρt : SuppAt dim (W 2) false ρ) (O : Square dim) (hO : ∀ w, D ≤ w → CommutesAt O w) :
    (O * (c_eval (andCom W rr M R Fa Fb Ft Fx B5 B6) ρ -
      conjBy (ccxP (W 0) (W 1) (W 2)) ρ)).trace = 0 := by
  rw [and_channel_clean W rr M R Fa Fb Ft Fx B5 B6 hw hb hf ρ hρ hρt, Matrix.mul_sub, trace_sub,
    invis_andJunkA W rr M R hw ha h5 h6 O hO, sub_self]

/-- A wire that is `|0⟩` is its own measured reset. -/
theorem resetWire_clean {t : Nat} {ρ : DensityMat dim} (h : SuppAt dim t false ρ) :
    c_eval (resetWire t) ρ = ρ :=
  cleanOne h

end template

#verify_clean invis_andJunkA
#verify_clean and_observable
#verify_clean and_clean_observable

end FormalRV.QParamPPM.CczTeleport
