import FormalRV.Audit.Gidney2025.Semantic.Readout.Fourier.QftFramedRun
import FormalRV.Audit.Gidney2025.Semantic.Readout.Fourier.HoareQftMeasureValues

/-!
# The parsed framed `gQftMeasure` row

This module reads the parsed framed `gQftMeasure` row. Its `assumes` (`inKet`) is the canonical family of no
stage, its `ensures` (writer `outW`, with the adders' records unnamed) is the branch `r` of the canonical
family of `w` stages, and its `given` slot band is the readout records. The amplitudes are evaluated through
the parsed `qftReadPhase` and `wordRev` defines; the writers write the spectator labels. The later sections
give the bands and basis columns, the two family columns, and the named wires (`wires_in`, `outW_wires`,
`rest_perm`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.QftMeasureFramed

open scoped BigOperators ComplexOrder
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open ResourceProof (gDefs)
open HoareReadoutContracts (evalF_div_any)
open HoareQftMeasureState (Inst Geo lab P P_top ω)
open HoareQftMeasureSteps (amp nrm)
open HoareQftMeasureValues (rail0B rail1B rail2B dataB recB slotB revE qftReadPhase_lookup
  phase_body_value outAmp_value two_pow_cast_ne evalF_omega evalF_sqrt)

qparmspec_def mrow from
  "FormalRV/Audit/Gidney2025/Gidney2025.prog" for "gQftMeasure"

/-! ### The parsed row -/

def spectB : Band := .range .q (.lit 0) (.var "dim")
def phaseS : SExpr := .app "qftReadPhase" [.var "w", .var "g", .var "s", .var "x"]
def idxR (b : String) : SExpr :=
  (SExpr.var "z").add (((SExpr.lit 2).pow (.var "dim")).mul (.var b))
def ampIn : SExpr :=
  ((SExpr.amp "α" (idxR "s")).mul
    (SExpr.omega ((SExpr.neg phaseS).sub (.var "k")) ((SExpr.lit 2).pow (.var "g")))).div
    ((SExpr.sqrt ((SExpr.lit 2).pow (.var "w"))).mul (.sqrt ((SExpr.lit 2).pow (.var "g"))))
def inW : Writer :=
  .tensor (.tensor (.tensor (.tensor (.tensor (.ketE (.var "z") spectB)
    (.ketConst false rail0B)) (.ketE (.var "k") rail1B)) (.ketConst false rail2B))
    (.ketE (.var "x") dataB)) (.ketConst false recB)
def inKet : Ket :=
  .sum "z" ((SExpr.lit 2).pow (.var "dim")) (.sum "s" ((SExpr.lit 2).pow (.var "w"))
    (.sum "x" ((SExpr.lit 2).pow (.var "w")) (.sum "k" ((SExpr.lit 2).pow (.var "g"))
      (.smul ampIn (.w inW)))))
def WW : SExpr :=
  ((SExpr.var "cb").add (.var "w")).add
    (((SExpr.var "w").sub (.lit 1)).mul ((SExpr.var "g").sub (.lit 1)))
def loB : Band := .range .q (.lit 0) (.var "cb")
def hiB : Band := .range .q WW (.var "dim")
def slotQ : Band := .range .q (.var "cb") ((SExpr.var "cb").add (.var "w"))
def ampOut : SExpr :=
  ((SExpr.amp "α" (idxR "r")).mul
    (SExpr.omega (SExpr.neg (.var "k")) ((SExpr.lit 2).pow (.var "g")))).div
    (SExpr.sqrt ((SExpr.lit 2).pow (.var "g")))
def outW : Writer :=
  .tensor (.tensor (.tensor (.tensor (.tensor (.tensor (.ketE (.var "z") loB)
    (.ketE (SExpr.shr (.var "z") WW) hiB)) (.ketConst false rail0B)) (.ketE (.var "k") rail1B))
    (.ketConst false rail2B)) (.ketE revE dataB)) (.ketE (.var "r") slotQ)
def outKet : Ket :=
  .sum "z" ((SExpr.lit 2).pow (.var "dim")) (.sum "k" ((SExpr.lit 2).pow (.var "g"))
    (.smul ampOut (.w outW)))

theorem mrow_binders : mrow.binders = [("r", some ((SExpr.lit 2).pow (.var "w"))), ("α", none)] :=
  rfl
theorem mrow_assumes : mrow.assumes = some { ket := inKet } := rfl
theorem mrow_ensures : mrow.ensures = some { ket := outKet } := rfl
theorem mrow_given : mrow.given = some (slotB, .var "r") := rfl
theorem mrow_requires : mrow.requires = ResourceProof.gQftReq.requires := rfl

/-! ### The amplitudes -/

theorem phase_valueS (Q : Inst) (F : Nat) (c : Ctx) (s x : Nat)
    (hw : c.lookupVar "w" = (Q.w : ℂ)) (hg : c.lookupVar "g" = (Q.g : ℂ))
    (hs : c.lookupVar "s" = (s : ℂ)) (hx : c.lookupVar "x" = (x : ℂ)) (hg1 : 1 ≤ Q.g) :
    SExpr.evalF gDefs (F + 2) c phaseS = ((P (Qr Q s) 0 x : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := qftReadPhase_lookup
  rw [phaseS, evalF_app_any gDefs (F + 1) c "qftReadPhase" "qftReadPhase" _ d hfind, hparams,
    hbody]
  have hwe : SExpr.evalF gDefs (F + 1) c (.var "w") = (Q.w : ℂ) := valN_var _ _ _ _ _ hw
  have hge : SExpr.evalF gDefs (F + 1) c (.var "g") = (Q.g : ℂ) := valN_var _ _ _ _ _ hg
  have hse : SExpr.evalF gDefs (F + 1) c (.var "s") = (s : ℂ) := valN_var _ _ _ _ _ hs
  have hxe : SExpr.evalF gDefs (F + 1) c (.var "x") = (x : ℂ) := valN_var _ _ _ _ _ hx
  refine phase_body_value (Qr Q s) F _ x ?_ ?_ ?_ ?_ hg1
  · simp [Ctx.lookupVar, hwe]
  · simp [Ctx.lookupVar, hge]
  · simp [Ctx.lookupVar, hse, Qr]
  · simp [Ctx.lookupVar, hxe]

theorem idx_value (Q : Inst) (F : Nat) (c : Ctx) (b : String) (z s : Nat)
    (hd : c.lookupVar "dim" = (Q.dim : ℂ)) (hz : c.lookupVar "z" = (z : ℂ))
    (hs : c.lookupVar b = (s : ℂ)) :
    toN (SExpr.evalF gDefs F c (idxR b)) = z + 2 ^ Q.dim * s :=
  valN_toN (valN_add _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hz)
    (valN_mul _ _ _ _ _ _ _ (valN_pow gDefs F c _ _ 2 Q.dim (valN_lit _ _ _ _)
      (valN_var _ _ _ _ _ hd)) (valN_var _ _ _ _ _ hs)))

theorem ampIn_value (Q : Inst) (F : Nat) (c : Ctx) (z s x k : Nat)
    (hw : c.lookupVar "w" = (Q.w : ℂ)) (hg : c.lookupVar "g" = (Q.g : ℂ))
    (hd : c.lookupVar "dim" = (Q.dim : ℂ)) (hz : c.lookupVar "z" = (z : ℂ))
    (hs : c.lookupVar "s" = (s : ℂ)) (hx : c.lookupVar "x" = (x : ℂ))
    (hk : c.lookupVar "k" = (k : ℂ)) (hg1 : 1 ≤ Q.g) :
    SExpr.evalF gDefs (F + 2) c ampIn =
      c.lookupAmp "α" (z + 2 ^ Q.dim * s) * amp (Qr Q s) 0 x k := by
  unfold amp nrm ω
  rw [ampIn, evalF_div_any, evalF_mul_any, evalF_amp, idx_value Q _ c "s" z s hd hz hs,
    evalF_omega, evalF_sub_any, evalF_neg_any, phase_valueS Q F c s x hw hg hs hx hg1,
    evalF_var_any, hk, evalF_mul_any, evalF_sqrt, evalF_sqrt,
    valN_pow gDefs (F + 2) c _ _ 2 Q.g (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hg),
    valN_pow gDefs (F + 2) c _ _ 2 Q.w (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hw),
    if_neg (two_pow_cast_ne Q.g)]
  simp only [Nat.sub_zero, Complex.natCast_re, Qr_w, Qr_g]
  push_cast
  ring_nf

theorem ampOut_value (Q : Inst) (F : Nat) (c : Ctx) (z r k : Nat)
    (hg : c.lookupVar "g" = (Q.g : ℂ)) (hd : c.lookupVar "dim" = (Q.dim : ℂ))
    (hz : c.lookupVar "z" = (z : ℂ)) (hr : c.lookupVar "r" = (r : ℂ))
    (hk : c.lookupVar "k" = (k : ℂ)) :
    SExpr.evalF gDefs (F + 2) c ampOut =
      c.lookupAmp "α" (z + 2 ^ Q.dim * r) * amp (Qr Q r) Q.w 0 k := by
  have h := outAmp_value (Qr Q r) F c k hg hk
  rw [HoareQftMeasureValues.outAmp, evalF_div_any] at h
  rw [ampOut, evalF_div_any, evalF_mul_any, evalF_amp, idx_value Q _ c "r" z r hd hz hr,
    mul_div_assoc, h]
  rfl

/-! ### The writers write the spectator labels -/

theorem cst_at (b : Bool) (a st n : Nat) (f : BasisFn) (q j : Nat) (hj : j < n)
    (hq : q = a + st * j) : (strideWires a st n).foldl (fun g w ↦ setAt g w b) f q = b := by
  apply foldl_setAtC_mem b _ f q
  rw [hq]
  exact (HoareQftMeasureValues.mem_strideWires _ _ _ _).mpr ⟨j, hj, rfl⟩

theorem cst_off (b : Bool) (a st n : Nat) (f : BasisFn) (q : Nat)
    (hq : ∀ t, t < n → q ≠ a + st * t) :
    (strideWires a st n).foldl (fun g w ↦ setAt g w b) f q = f q :=
  foldl_setAtC_notMem b _ f q (fun w hw he ↦ by
    obtain ⟨t, ht, rfl⟩ := (HoareQftMeasureValues.mem_strideWires _ _ _ _).mp hw
    exact hq t ht he.symm)

/-- the label the `assumes` writer writes -/
def inLabel (Q : Inst) (z x k : Nat) : Nat → Bool :=
  (strideWires Q.cb 1 (Q.w + (Q.w - 1) * (Q.g - 1))).foldl (fun g q ↦ setAt g q false)
    (writeBits (strideWires Q.base 1 Q.w) x
      ((strideWires (Q.gradBase + 2) 3 Q.g).foldl (fun g q ↦ setAt g q false)
        (writeBits (strideWires (Q.gradBase + 1) 3 Q.g) k
          ((strideWires Q.gradBase 3 Q.g).foldl (fun g q ↦ setAt g q false)
            (writeBits (strideWires 0 1 Q.dim) z (fun _ ↦ false))))))

theorem not_named (Q : Inst) (i : Nat)
    (ho : HoareQftMeasureLowering.Outside Q.base Q.w Q.gradBase Q.g Q.cb i) (m : Nat) :
    ¬ Named (Qr Q m) i := by
  rintro (h | h | h) <;> simp only [Qr_gradBase, Qr_g, Qr_base, Qr_w, Qr_cb] at h
  · exact ho.grad (i - Q.gradBase) (by omega) (by omega)
  · exact ho.data (i - Q.base) (by omega) (by omega)
  · exact ho.record (i - Q.cb) (by omega) (by omega)

theorem inLabel_eq (Q : Inst) (G : Geo Q) (z x k : Nat) :
    inLabel Q z x k = labZ (Qr Q 0) z 0 0 x k := by
  have hgb := G.grad_sep; have hbc := G.base_cb; have hcd := G.cb_dim; have hg := G.g2
  have hG0 := geo_r Q G 0 (Nat.two_pow_pos _)
  funext i
  unfold inLabel
  rcases HoareQftMeasureState.classify Q G i with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ |
    ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ho
  · simp only [HoareQftMeasureState.rail0] at *
    rw [cst_off _ _ _ _ _ _ (fun t ht ↦ by omega),
      writeBits_stride_off _ _ _ _ _ _ (fun t ht ↦ by omega),
      cst_off _ _ _ _ _ _ (fun t ht ↦ by omega),
      writeBits_stride_off _ _ _ _ _ _ (fun t ht ↦ by omega), cst_at _ _ _ _ _ _ j hj rfl,
      labZ_named _ _ _ _ _ _ _ (by left; simp only [Qr_gradBase, Qr_g]; omega)]
    exact (HoareQftMeasureState.lab_rail0 (Qr Q 0) hG0 _ _ _ _ j hj).symm
  · simp only [HoareQftMeasureState.rail1] at *
    rw [cst_off _ _ _ _ _ _ (fun t ht ↦ by omega),
      writeBits_stride_off _ _ _ _ _ _ (fun t ht ↦ by omega),
      cst_off _ _ _ _ _ _ (fun t ht ↦ by omega),
      show Q.gradBase + 3 * j + 1 = Q.gradBase + 1 + 3 * j by ring,
      writeBits_stride_at _ _ _ (by norm_num) _ _ _ hj,
      labZ_named _ _ _ _ _ _ _ (by left; simp only [Qr_gradBase, Qr_g]; omega),
      show Q.gradBase + 1 + 3 * j = HoareQftMeasureState.rail1 (Qr Q 0) j by
        unfold HoareQftMeasureState.rail1 Qr; dsimp only; ring]
    exact (HoareQftMeasureState.lab_rail1 (Qr Q 0) _ _ _ _ j hj).symm
  · simp only [HoareQftMeasureState.rail2] at *
    rw [cst_off _ _ _ _ _ _ (fun t ht ↦ by omega),
      writeBits_stride_off _ _ _ _ _ _ (fun t ht ↦ by omega),
      cst_at _ _ _ _ _ _ j hj (by ring),
      labZ_named _ _ _ _ _ _ _ (by left; simp only [Qr_gradBase, Qr_g]; omega)]
    exact (HoareQftMeasureState.lab_rail2 (Qr Q 0) hG0 _ _ _ _ j hj).symm
  · rw [cst_off _ _ _ _ _ _ (fun t ht ↦ by omega),
      show Q.base + j = Q.base + 1 * j by ring, writeBits_stride_at _ _ _ (by norm_num) _ _ _ hj,
      labZ_named _ _ _ _ _ _ _ (by right; left; simp only [Qr_base, Qr_w]; omega),
      show Q.base + 1 * j = (Qr Q 0).base + j by simp only [Qr_base]; ring]
    exact (HoareQftMeasureState.lab_data_lo (Qr Q 0) hG0 _ _ _ _ j
      (by simp only [Qr_w]; omega)).symm
  · rw [cst_at _ _ _ _ _ _ j hj (by ring),
      labZ_named _ _ _ _ _ _ _ (by right; right; simp only [Qr_cb, Qr_w, Qr_g]; omega)]
    exact (HoareQftMeasureState.lab_zero (Qr Q 0) _ _ _ _ _
      (fun t ht ↦ by simp only [Qr_g, Qr_gradBase] at ht ⊢; omega)
      (fun t ht ↦ by simp only [Qr_w, Qr_base] at ht ⊢; omega)
      (fun t ht ↦ absurd ht (Nat.not_lt_zero _))).symm
  · rw [cst_off _ _ _ _ _ _ (fun t ht ↦ by have := ho.record t ht; omega),
      writeBits_stride_off _ _ _ _ _ _ (fun t ht ↦ by have := ho.data t ht; omega),
      cst_off _ _ _ _ _ _ (fun t ht ↦ by have := ho.grad (3 * t + 2) (by omega); omega),
      writeBits_stride_off _ _ _ _ _ _ (fun t ht ↦ by
        have := ho.grad (3 * t + 1) (by omega); omega),
      cst_off _ _ _ _ _ _ (fun t ht ↦ by have := ho.grad (3 * t) (by omega); omega)]
    by_cases hi : i < Q.dim
    · have e := writeBits_stride_at 0 1 z (by norm_num) Q.dim (fun _ ↦ false) i hi
      rw [show 0 + 1 * i = i by ring] at e
      rw [e, labZ_spect (Qr Q 0) z 0 0 x k i hi (not_named Q i ho 0)]
    · rw [writeBits_stride_off _ _ _ _ _ _ (fun t ht ↦ by omega)]
      unfold labZ
      rw [writeAll_high (Qr Q 0) z _ (fun q hq ↦ lab_high (Qr Q 0) hG0 _ _ _ _ q
        (Nat.zero_le _) hq) i (by simp only [Qr_dim]; omega)]

/-- the top of the record band -/
def topW (Q : Inst) : Nat := Q.cb + Q.w + (Q.w - 1) * (Q.g - 1)

/-- the label the `ensures` writer writes -/
def outLabel (Q : Inst) (z k r : Nat) : Nat → Bool :=
  writeBits (strideWires Q.cb 1 Q.w) r
    (writeBits (strideWires Q.base 1 Q.w) (HoareQftMeasureValues.revN (Qr Q r))
      ((strideWires (Q.gradBase + 2) 3 Q.g).foldl (fun g q ↦ setAt g q false)
        (writeBits (strideWires (Q.gradBase + 1) 3 Q.g) k
          ((strideWires Q.gradBase 3 Q.g).foldl (fun g q ↦ setAt g q false)
            (writeBits (strideWires (topW Q) 1 (Q.dim - topW Q)) (z / 2 ^ topW Q)
              (writeBits (strideWires 0 1 Q.cb) z (fun _ ↦ false)))))))

theorem outLabel_eq (Q : Inst) (G : Geo Q) (z k r : Nat) (hr : r < 2 ^ Q.w) :
    outLabel Q z k r = labZ (Qr Q r) z Q.w Q.w 0 k := by
  have hgb := G.grad_sep; have hbc := G.base_cb; have hcd := G.cb_dim; have hg := G.g2
  have hw1 := G.w_pos
  have hGr := geo_r Q G r hr
  have ht : topW Q = Q.cb + Q.w + (Q.w - 1) * (Q.g - 1) := rfl
  funext i
  unfold outLabel
  rcases HoareQftMeasureState.classify Q G i with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ |
    ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ho
  · simp only [HoareQftMeasureState.rail0] at *
    rw [writeBits_stride_off _ _ _ _ _ _ (fun t ht ↦ by omega),
      writeBits_stride_off _ _ _ _ _ _ (fun t ht ↦ by omega),
      cst_off _ _ _ _ _ _ (fun t ht ↦ by omega),
      writeBits_stride_off _ _ _ _ _ _ (fun t ht ↦ by omega), cst_at _ _ _ _ _ _ j hj rfl,
      labZ_named _ _ _ _ _ _ _ (by left; simp only [Qr_gradBase, Qr_g]; omega)]
    exact (HoareQftMeasureState.lab_rail0 (Qr Q r) hGr _ _ _ _ j hj).symm
  · simp only [HoareQftMeasureState.rail1] at *
    rw [writeBits_stride_off _ _ _ _ _ _ (fun t ht ↦ by omega),
      writeBits_stride_off _ _ _ _ _ _ (fun t ht ↦ by omega),
      cst_off _ _ _ _ _ _ (fun t ht ↦ by omega),
      show Q.gradBase + 3 * j + 1 = Q.gradBase + 1 + 3 * j by ring,
      writeBits_stride_at _ _ _ (by norm_num) _ _ _ hj,
      labZ_named _ _ _ _ _ _ _ (by left; simp only [Qr_gradBase, Qr_g]; omega),
      show Q.gradBase + 1 + 3 * j = HoareQftMeasureState.rail1 (Qr Q r) j by
        unfold HoareQftMeasureState.rail1 Qr; dsimp only; ring]
    exact (HoareQftMeasureState.lab_rail1 (Qr Q r) _ _ _ _ j hj).symm
  · simp only [HoareQftMeasureState.rail2] at *
    rw [writeBits_stride_off _ _ _ _ _ _ (fun t ht ↦ by omega),
      writeBits_stride_off _ _ _ _ _ _ (fun t ht ↦ by omega),
      cst_at _ _ _ _ _ _ j hj (by ring),
      labZ_named _ _ _ _ _ _ _ (by left; simp only [Qr_gradBase, Qr_g]; omega)]
    exact (HoareQftMeasureState.lab_rail2 (Qr Q r) hGr _ _ _ _ j hj).symm
  · rw [writeBits_stride_off _ _ _ _ _ _ (fun t ht ↦ by omega),
      show Q.base + j = Q.base + 1 * j by ring, writeBits_stride_at _ _ _ (by norm_num) _ _ _ hj,
      HoareQftMeasureValues.revN_testBit (Qr Q r) j hj,
      labZ_named _ _ _ _ _ _ _ (by right; left; simp only [Qr_base, Qr_w]; omega),
      show Q.base + 1 * j = (Qr Q r).base + j by simp only [Qr_base]; ring]
    exact (HoareQftMeasureState.lab_data_hi (Qr Q r) hGr _ _ _ _ j
      (by simp only [Qr_w]; omega) hj).symm
  · by_cases hjw : j < Q.w
    · rw [show Q.cb + j = Q.cb + 1 * j by ring, writeBits_stride_at _ _ _ (by norm_num) _ _ _ hjw,
        labZ_named _ _ _ _ _ _ _ (by right; right; simp only [Qr_cb, Qr_w, Qr_g]; omega),
        show Q.cb + 1 * j = (Qr Q r).cb + j by simp only [Qr_cb]; ring]
      exact (HoareQftMeasureState.lab_rec (Qr Q r) hGr _ _ _ _ j hjw).symm
    · rw [writeBits_stride_off _ _ _ _ _ _ (fun t ht ↦ by omega),
        writeBits_stride_off _ _ _ _ _ _ (fun t ht ↦ by omega),
        cst_off _ _ _ _ _ _ (fun t ht ↦ by omega),
        writeBits_stride_off _ _ _ _ _ _ (fun t ht ↦ by omega),
        cst_off _ _ _ _ _ _ (fun t ht ↦ by omega),
        writeBits_stride_off _ _ _ _ _ _ (fun t ht ↦ by omega),
        writeBits_stride_off _ _ _ _ _ _ (fun t ht ↦ by omega),
        labZ_named _ _ _ _ _ _ _ (by right; right; simp only [Qr_cb, Qr_w, Qr_g]; omega)]
      exact (HoareQftMeasureState.lab_zero (Qr Q r) _ _ _ _ _
        (fun t ht ↦ by simp only [Qr_g, Qr_gradBase] at ht ⊢; omega)
        (fun t ht ↦ by simp only [Qr_w, Qr_base] at ht ⊢; omega)
        (fun t ht ↦ by simp only [Qr_cb] at ht ⊢; omega)).symm
  · rw [writeBits_stride_off _ _ _ _ _ _ (fun t ht ↦ by have := ho.record t (by omega); omega),
      writeBits_stride_off _ _ _ _ _ _ (fun t ht ↦ by have := ho.data t ht; omega),
      cst_off _ _ _ _ _ _ (fun t ht ↦ by have := ho.grad (3 * t + 2) (by omega); omega),
      writeBits_stride_off _ _ _ _ _ _ (fun t ht ↦ by
        have := ho.grad (3 * t + 1) (by omega); omega),
      cst_off _ _ _ _ _ _ (fun t ht ↦ by have := ho.grad (3 * t) (by omega); omega)]
    by_cases hcb : i < Q.cb
    · rw [writeBits_stride_off _ _ _ _ _ _ (fun t ht ↦ by omega)]
      have e := writeBits_stride_at 0 1 z (by norm_num) Q.cb (fun _ ↦ false) i hcb
      rw [show 0 + 1 * i = i by ring] at e
      rw [e, labZ_spect (Qr Q r) z Q.w Q.w 0 k i (by simp only [Qr_dim]; omega)
        (not_named Q i ho r)]
    · have hti : topW Q ≤ i := by
        by_contra hlt
        exact ho.record (i - Q.cb) (by rw [ht] at hlt; omega) (by omega)
      by_cases hi : i < Q.dim
      · have e := writeBits_stride_at (topW Q) 1 (z / 2 ^ topW Q) (by norm_num) (Q.dim - topW Q)
          (writeBits (strideWires 0 1 Q.cb) z (fun _ ↦ false)) (i - topW Q) (by omega)
        rw [show topW Q + 1 * (i - topW Q) = i by omega, Nat.testBit_div_two_pow,
          show i - topW Q + topW Q = i by omega] at e
        rw [e, labZ_spect (Qr Q r) z Q.w Q.w 0 k i hi (not_named Q i ho r)]
      · rw [writeBits_stride_off _ _ _ _ _ _ (fun t ht ↦ by omega),
          writeBits_stride_off _ _ _ _ _ _ (fun t ht ↦ by omega)]
        unfold labZ
        rw [writeAll_high (Qr Q r) z _
          (fun q hq ↦ lab_high (Qr Q r) hGr Q.w Q.w 0 k q (le_refl _) hq) i
          (by simp only [Qr_dim]; omega)]

/-! ### The bands and the basis columns -/

/-- the row's values in a context -/
structure QV (Q : Inst) (c : Ctx) : Prop where
  w : c.lookupVar "w" = (Q.w : ℂ)
  g : c.lookupVar "g" = (Q.g : ℂ)
  gradBase : c.lookupVar "gradBase" = (Q.gradBase : ℂ)
  base : c.lookupVar "base" = (Q.base : ℂ)
  cb : c.lookupVar "cb" = (Q.cb : ℂ)
  dim : c.lookupVar "dim" = (Q.dim : ℂ)

theorem QV.bind {Q : Inst} {c : Ctx} (h : QV Q c) (name : String)
    (hn : name ≠ "w" ∧ name ≠ "g" ∧ name ≠ "gradBase" ∧ name ≠ "base" ∧ name ≠ "cb" ∧
      name ≠ "dim") (z : ℂ) : QV Q (c.withVar name z) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hn
  exact ⟨by rw [lookupVar_withVar_ne' _ _ _ _ h1]; exact h.w,
    by rw [lookupVar_withVar_ne' _ _ _ _ h2]; exact h.g,
    by rw [lookupVar_withVar_ne' _ _ _ _ h3]; exact h.gradBase,
    by rw [lookupVar_withVar_ne' _ _ _ _ h4]; exact h.base,
    by rw [lookupVar_withVar_ne' _ _ _ _ h5]; exact h.cb,
    by rw [lookupVar_withVar_ne' _ _ _ _ h6]; exact h.dim⟩

section bands
variable {Q : Inst} (G : Geo Q) (F : Nat) {c : Ctx} (h : QV Q c)
include h

theorem spectB_wires : spectB.wires gDefs F c = strideWires 0 1 Q.dim := by
  rw [spectB, wires_range_q gDefs F c _ _ 0 Q.dim (valN_lit _ _ _ _) (valN_var _ _ _ _ _ h.dim),
    Nat.sub_zero]

theorem loB_wires : loB.wires gDefs F c = strideWires 0 1 Q.cb := by
  rw [loB, wires_range_q gDefs F c _ _ 0 Q.cb (valN_lit _ _ _ _) (valN_var _ _ _ _ _ h.cb),
    Nat.sub_zero]

include G in
theorem WW_value : SExpr.evalF gDefs F c WW = (topW Q : ℂ) := by
  have hw1 := G.w_pos; have hg := G.g2
  exact valN_add _ _ _ _ _ _ _
    (valN_add _ _ _ _ _ _ _ (valN_var _ _ _ _ _ h.cb) (valN_var _ _ _ _ _ h.w))
    (valN_mul _ _ _ _ _ _ _
      (valN_sub _ _ _ _ _ _ _ (valN_var _ _ _ _ _ h.w) (valN_lit _ _ _ _) hw1)
      (valN_sub _ _ _ _ _ _ _ (valN_var _ _ _ _ _ h.g) (valN_lit _ _ _ _) (by omega)))

include G in
theorem hiB_wires : hiB.wires gDefs F c = strideWires (topW Q) 1 (Q.dim - topW Q) := by
  rw [hiB, wires_range_q gDefs F c _ _ (topW Q) Q.dim (WW_value G F h) (valN_var _ _ _ _ _ h.dim)]

theorem slotQ_wires : slotQ.wires gDefs F c = strideWires Q.cb 1 Q.w := by
  rw [slotQ, wires_range_q gDefs F c _ _ Q.cb (Q.cb + Q.w) (valN_var _ _ _ _ _ h.cb)
    (valN_add _ _ _ _ _ _ _ (valN_var _ _ _ _ _ h.cb) (valN_var _ _ _ _ _ h.w))]
  congr 1; omega

include G in
theorem basis_in (z x k : Nat) (hz : c.lookupVar "z" = (z : ℂ)) (hx : c.lookupVar "x" = (x : ℂ))
    (hk : c.lookupVar "k" = (k : ℂ)) :
    basisOf gDefs F c inW (fun _ ↦ false) = labZ (Qr Q 0) z 0 0 x k := by
  have hw1 : 1 ≤ Q.w := G.w_pos
  have hg1 : 1 ≤ Q.g := by have := G.g2; omega
  rw [← inLabel_eq Q G z x k]
  simp only [inW, basisOf, spectB_wires F h, HoareQftMeasureValues.rail0_wires Q F c h.g h.gradBase,
    HoareQftMeasureValues.rail1_wires Q F c h.g h.gradBase,
    HoareQftMeasureValues.rail2_wires Q F c h.g h.gradBase,
    HoareQftMeasureValues.data_wires Q F c h.w h.base,
    HoareQftMeasureValues.rec_wires Q F c h.w h.g h.cb hw1 hg1,
    valN_toN (valN_var _ _ _ _ _ hz), valN_toN (valN_var _ _ _ _ _ hx),
    valN_toN (valN_var _ _ _ _ _ hk)]
  rfl

include G in
theorem basis_out (z k r : Nat) (hr : r < 2 ^ Q.w) (hz : c.lookupVar "z" = (z : ℂ))
    (hk : c.lookupVar "k" = (k : ℂ)) (hrv : c.lookupVar "r" = (r : ℂ)) :
    basisOf gDefs (F + 2) c outW (fun _ ↦ false) = labZ (Qr Q r) z Q.w Q.w 0 k := by
  have hw1 : 1 ≤ Q.w := G.w_pos
  rw [← outLabel_eq Q G z k r hr]
  have hshr : toN (SExpr.evalF gDefs (F + 2) c (SExpr.shr (.var "z") WW)) = z / 2 ^ topW Q :=
    valN_toN (valN_shr _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hz) (WW_value G (F + 2) h))
  have hrev : toN (SExpr.evalF gDefs (F + 2) c revE) = HoareQftMeasureValues.revN (Qr Q r) :=
    valN_toN (HoareQftMeasureValues.rev_value (Qr Q r) F c h.w hrv hw1)
  simp only [outW, basisOf, loB_wires (F + 2) h, hiB_wires G (F + 2) h,
    HoareQftMeasureValues.rail0_wires Q (F + 2) c h.g h.gradBase,
    HoareQftMeasureValues.rail1_wires Q (F + 2) c h.g h.gradBase,
    HoareQftMeasureValues.rail2_wires Q (F + 2) c h.g h.gradBase,
    HoareQftMeasureValues.data_wires Q (F + 2) c h.w h.base, slotQ_wires (F + 2) h,
    valN_toN (valN_var _ _ _ _ _ hz), valN_toN (valN_var _ _ _ _ _ hk),
    valN_toN (valN_var _ _ _ _ _ hrv), hshr, hrev]
  rfl

end bands

/-! ### The two family columns -/

theorem ctx4_vals (c : Ctx) (z s x k : Nat) :
    let c4 := (((c.withVar "z" (z : ℂ)).withVar "s" (s : ℂ)).withVar "x" (x : ℂ)).withVar "k"
      (k : ℂ)
    c4.lookupVar "z" = (z : ℂ) ∧ c4.lookupVar "s" = (s : ℂ) ∧ c4.lookupVar "x" = (x : ℂ) ∧
      c4.lookupVar "k" = (k : ℂ) := by
  simp [Ctx.withVar, Ctx.lookupVar]

theorem pamp_zero (Q : Inst) (G : Geo Q) (α : Nat → ℂ) (i : Idx) :
    pamp Q α 0 0 i = α (i.1 + 2 ^ Q.dim * i.2.1) * amp (Qr Q i.2.1) 0 i.2.2.1 i.2.2.2 := by
  have hg1 : 1 ≤ (Qr Q i.2.1).g := by have := G.g2; simp only [Qr_g]; omega
  unfold pamp HoareQftMeasureSteps.preAmp
  rw [if_pos (by rw [pow_zero]; exact Nat.mod_one _), HoareQftMeasureState.kickWord_zero _ hg1,
    Nat.cast_zero,
    HoareQftMeasureState.ω_zero, one_mul]

theorem vec_in (Q : Inst) (G : Geo Q) (F : Nat) (c : Ctx) (h : QV Q c) :
    Ket.toVec gDefs (F + 2) c Q.dim inKet =
      ∑ i ∈ SS Q 0, pamp Q (c.lookupAmp "α") 0 0 i • f_to_vec Q.dim (clab Q 0 0 i) := by
  have hg1 : 1 ≤ Q.g := by have := G.g2; omega
  rw [inKet, HoareQftMeasureValues.sum_toVec _ _ _ _ _ _ _ (2 ^ Q.dim)
    (valN_pow _ _ _ _ _ 2 Q.dim (valN_lit _ _ _ _) (valN_var _ _ _ _ _ h.dim)), sum_SS]
  refine Finset.sum_congr rfl (fun z _ ↦ ?_)
  have h1 := h.bind "z" (by decide) (z : ℂ)
  rw [HoareQftMeasureValues.sum_toVec _ _ _ _ _ _ _ (2 ^ Q.w)
    (valN_pow _ _ _ _ _ 2 Q.w (valN_lit _ _ _ _) (valN_var _ _ _ _ _ h1.w))]
  refine Finset.sum_congr rfl (fun s _ ↦ ?_)
  have h2 := h1.bind "s" (by decide) (s : ℂ)
  rw [HoareQftMeasureValues.sum_toVec _ _ _ _ _ _ _ (2 ^ Q.w)
    (valN_pow _ _ _ _ _ 2 Q.w (valN_lit _ _ _ _) (valN_var _ _ _ _ _ h2.w)), Nat.sub_zero]
  refine Finset.sum_congr rfl (fun x _ ↦ ?_)
  have h3 := h2.bind "x" (by decide) (x : ℂ)
  rw [HoareQftMeasureValues.sum_toVec _ _ _ _ _ _ _ (2 ^ Q.g)
    (valN_pow _ _ _ _ _ 2 Q.g (valN_lit _ _ _ _) (valN_var _ _ _ _ _ h3.g))]
  refine Finset.sum_congr rfl (fun k _ ↦ ?_)
  have h4 := h3.bind "k" (by decide) (k : ℂ)
  obtain ⟨hz, hs, hx, hk⟩ := ctx4_vals c z s x k
  rw [toVec_smul, toVec_of_isBasis _ _ _ _ _ rfl, basis_in G _ h4 z x k hz hx hk,
    ampIn_value Q F _ z s x k h4.w h4.g h4.dim hz hs hx hk hg1, pamp_zero Q G]
  rfl

theorem vec_out (Q : Inst) (G : Geo Q) (F : Nat) (c : Ctx) (h : QV Q c) (r : Nat)
    (hr : r < 2 ^ Q.w) (hrv : c.lookupVar "r" = (r : ℂ)) :
    Ket.toVec gDefs (F + 2) c Q.dim outKet =
      ∑ i ∈ SS Q Q.w, camp Q (c.lookupAmp "α") Q.w r i • f_to_vec Q.dim (clab Q Q.w r i) := by
  rw [outKet, HoareQftMeasureValues.sum_toVec _ _ _ _ _ _ _ (2 ^ Q.dim)
    (valN_pow _ _ _ _ _ 2 Q.dim (valN_lit _ _ _ _) (valN_var _ _ _ _ _ h.dim)), sum_SS]
  refine Finset.sum_congr rfl (fun z _ ↦ ?_)
  rw [Nat.sub_self, pow_zero, Finset.sum_eq_single_of_mem r (Finset.mem_range.mpr hr)
    (fun s hs hne ↦ Finset.sum_eq_zero (fun x _ ↦ Finset.sum_eq_zero (fun k _ ↦ by
      unfold camp
      rw [if_neg (by rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hs)]; exact hne), zero_smul])))]
  simp only [Finset.sum_range_one]
  have h1 := h.bind "z" (by decide) (z : ℂ)
  rw [HoareQftMeasureValues.sum_toVec _ _ _ _ _ _ _ (2 ^ Q.g)
    (valN_pow _ _ _ _ _ 2 Q.g (valN_lit _ _ _ _) (valN_var _ _ _ _ _ h1.g))]
  refine Finset.sum_congr rfl (fun k _ ↦ ?_)
  have h2 := h1.bind "k" (by decide) (k : ℂ)
  have hz : ((c.withVar "z" (z : ℂ)).withVar "k" (k : ℂ)).lookupVar "z" = (z : ℂ) := by
    simp [Ctx.withVar, Ctx.lookupVar]
  have hk : ((c.withVar "z" (z : ℂ)).withVar "k" (k : ℂ)).lookupVar "k" = (k : ℂ) := by
    simp [Ctx.withVar, Ctx.lookupVar]
  have hr2 : ((c.withVar "z" (z : ℂ)).withVar "k" (k : ℂ)).lookupVar "r" = (r : ℂ) := by
    rw [lookupVar_withVar_ne' _ _ _ _ (by decide), lookupVar_withVar_ne' _ _ _ _ (by decide)]
    exact hrv
  rw [toVec_smul, toVec_of_isBasis _ _ _ _ _ rfl, basis_out G F h2 z k r hr hz hk hr2,
    ampOut_value Q F _ z r k h2.g h2.dim hz hr2 hk]
  unfold camp
  rw [if_pos (Nat.mod_eq_of_lt hr)]
  rfl

/-! ### The named wires -/

theorem mem_restWires_iff (dim : Nat) (ws : List Nat) (q : Nat) :
    q ∈ restWires dim ws ↔ q < dim ∧ q ∉ ws := by
  simp [restWires, List.mem_filter, List.mem_range]

theorem wires_in (Q : Inst) (F : Nat) (c : Ctx) (h : QV Q c) :
    restWires Q.dim (Ket.wires gDefs (F + 2) c inKet) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro q hq
  obtain ⟨hqd, hqn⟩ := (mem_restWires_iff _ _ _).mp hq
  apply hqn
  rw [inKet, HoareQftMeasureValues.mem_wires_sum _ _ _ _ _ _ (2 ^ Q.dim)
    (valN_toN (valN_pow _ _ _ _ _ 2 Q.dim (valN_lit _ _ _ _) (valN_var _ _ _ _ _ h.dim))) q]
  refine ⟨0, Nat.two_pow_pos _, ?_⟩
  have h1 := h.bind "z" (by decide) ((0 : ℕ) : ℂ)
  rw [HoareQftMeasureValues.mem_wires_sum _ _ _ _ _ _ (2 ^ Q.w)
    (valN_toN (valN_pow _ _ _ _ _ 2 Q.w (valN_lit _ _ _ _) (valN_var _ _ _ _ _ h1.w))) q]
  refine ⟨0, Nat.two_pow_pos _, ?_⟩
  have h2 := h1.bind "s" (by decide) ((0 : ℕ) : ℂ)
  rw [HoareQftMeasureValues.mem_wires_sum _ _ _ _ _ _ (2 ^ Q.w)
    (valN_toN (valN_pow _ _ _ _ _ 2 Q.w (valN_lit _ _ _ _) (valN_var _ _ _ _ _ h2.w))) q]
  refine ⟨0, Nat.two_pow_pos _, ?_⟩
  have h3 := h2.bind "x" (by decide) ((0 : ℕ) : ℂ)
  rw [HoareQftMeasureValues.mem_wires_sum _ _ _ _ _ _ (2 ^ Q.g)
    (valN_toN (valN_pow _ _ _ _ _ 2 Q.g (valN_lit _ _ _ _) (valN_var _ _ _ _ _ h3.g))) q]
  refine ⟨0, Nat.two_pow_pos _, ?_⟩
  have h4 := h3.bind "k" (by decide) ((0 : ℕ) : ℂ)
  rw [HoareQftMeasureValues.wires_smul, HoareQftMeasureValues.wires_w]
  simp only [inW, Writer.wires, List.mem_append]
  left; left; left; left; left
  rw [spectB_wires _ h4, HoareQftMeasureValues.mem_strideWires]
  exact ⟨q, hqd, by ring⟩

theorem outW_wires (Q : Inst) (G : Geo Q) (F : Nat) (c : Ctx) (h : QV Q c) :
    Writer.wires gDefs (F + 2) c outW =
      strideWires 0 1 Q.cb ++ strideWires (topW Q) 1 (Q.dim - topW Q) ++
        strideWires Q.gradBase 3 Q.g ++ strideWires (Q.gradBase + 1) 3 Q.g ++
        strideWires (Q.gradBase + 2) 3 Q.g ++ strideWires Q.base 1 Q.w ++
        strideWires Q.cb 1 Q.w := by
  simp only [outW, Writer.wires, loB_wires _ h, hiB_wires G _ h,
    HoareQftMeasureValues.rail0_wires Q _ c h.g h.gradBase,
    HoareQftMeasureValues.rail1_wires Q _ c h.g h.gradBase,
    HoareQftMeasureValues.rail2_wires Q _ c h.g h.gradBase,
    HoareQftMeasureValues.data_wires Q _ c h.w h.base, slotQ_wires _ h]

theorem mem_out_iff (Q : Inst) (G : Geo Q) (F : Nat) (c : Ctx) (h : QV Q c) (q : Nat) :
    q ∈ Ket.wires gDefs (F + 2) c outKet ↔
      q < Q.cb ∨ (topW Q ≤ q ∧ q < Q.dim) ∨ (Q.cb ≤ q ∧ q < Q.cb + Q.w) := by
  have hgb := G.grad_sep; have hbc := G.base_cb; have hcd := G.cb_dim
  have ht : topW Q = Q.cb + Q.w + (Q.w - 1) * (Q.g - 1) := rfl
  rw [outKet, HoareQftMeasureValues.mem_wires_sum _ _ _ _ _ _ (2 ^ Q.dim)
    (valN_toN (valN_pow _ _ _ _ _ 2 Q.dim (valN_lit _ _ _ _) (valN_var _ _ _ _ _ h.dim))) q]
  constructor
  · rintro ⟨z, _, hq⟩
    have h1 := h.bind "z" (by decide) ((z : ℕ) : ℂ)
    rw [HoareQftMeasureValues.mem_wires_sum _ _ _ _ _ _ (2 ^ Q.g)
      (valN_toN (valN_pow _ _ _ _ _ 2 Q.g (valN_lit _ _ _ _) (valN_var _ _ _ _ _ h1.g))) q] at hq
    obtain ⟨k, _, hq⟩ := hq
    have h2 := h1.bind "k" (by decide) ((k : ℕ) : ℂ)
    rw [HoareQftMeasureValues.wires_smul, HoareQftMeasureValues.wires_w,
      outW_wires Q G F _ h2] at hq
    simp only [List.mem_append, HoareQftMeasureValues.mem_strideWires] at hq
    rcases hq with ((((((⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) |
      ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) <;> omega
  · intro hq
    refine ⟨0, Nat.two_pow_pos _, ?_⟩
    have h1 := h.bind "z" (by decide) ((0 : ℕ) : ℂ)
    rw [HoareQftMeasureValues.mem_wires_sum _ _ _ _ _ _ (2 ^ Q.g)
      (valN_toN (valN_pow _ _ _ _ _ 2 Q.g (valN_lit _ _ _ _) (valN_var _ _ _ _ _ h1.g))) q]
    refine ⟨0, Nat.two_pow_pos _, ?_⟩
    have h2 := h1.bind "k" (by decide) ((0 : ℕ) : ℂ)
    rw [HoareQftMeasureValues.wires_smul, HoareQftMeasureValues.wires_w, outW_wires Q G F _ h2]
    simp only [List.mem_append, HoareQftMeasureValues.mem_strideWires]
    rcases hq with hq | hq | hq
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨q, hq, by ring⟩)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨q - topW Q, by omega, by omega⟩)))))
    · exact Or.inr ⟨q - Q.cb, by omega, by omega⟩

theorem rest_out_iff (Q : Inst) (G : Geo Q) (F : Nat) (c : Ctx) (h : QV Q c) (q : Nat) :
    q ∈ restWires Q.dim (Ket.wires gDefs (F + 2) c outKet) ↔
      Q.cb + Q.w ≤ q ∧ q < topW Q := by
  rw [mem_restWires_iff, mem_out_iff Q G F c h q]
  have hcd := G.cb_dim
  have ht : topW Q = Q.cb + Q.w + (Q.w - 1) * (Q.g - 1) := rfl
  omega

theorem mem_Bn_iff (Q : Inst) (G : Geo Q) (n : Nat) (q : Nat) :
    q ∈ Bn Q n ↔ Q.cb + Q.w ≤ q ∧ q < Q.cb + Q.w + n * (Q.g - 1) := by
  have hg := G.g2
  induction n with
  | zero => simp [Bn]
  | succ n ih =>
    simp only [Bn, List.mem_append, HoareAddNoCarryChain.mem_recsD, ih]
    unfold HoareQftMeasureLowering.adderRec
    rw [show 1 + n - 1 = n by omega, show Q.g - 2 + 1 = Q.g - 1 by omega, Nat.succ_mul]
    omega

theorem Bn_nodup (Q : Inst) (G : Geo Q) : ∀ n, (Bn Q n).Nodup
  | 0 => List.nodup_nil
  | n + 1 => by
    rw [Bn]
    refine List.Nodup.append (HoareAddNoCarryRow.recsD_nodup _ _) (Bn_nodup Q G n) ?_
    intro a ha hb
    have h1 := (HoareAddNoCarryChain.mem_recsD _ _ _).mp ha
    have h2 := (mem_Bn_iff Q G n a).mp hb
    unfold HoareQftMeasureLowering.adderRec at h1
    rw [show 1 + n - 1 = n by omega] at h1
    omega

theorem rest_perm (Q : Inst) (G : Geo Q) (F : Nat) (c : Ctx) (h : QV Q c) :
    (restWires Q.dim (Ket.wires gDefs (F + 2) c outKet)).Perm (Bn Q (Q.w - 1)) := by
  apply List.perm_of_nodup_nodup_toFinset_eq
    (by unfold restWires; exact List.Nodup.filter _ List.nodup_range) (Bn_nodup Q G _)
  ext q
  simp only [List.mem_toFinset]
  rw [rest_out_iff Q G F c h q, mem_Bn_iff Q G (Q.w - 1) q]
  rfl

#verify_clean wires_in
#verify_clean rest_perm

end FormalRV.Audit.Gidney2025.QftMeasureFramed
