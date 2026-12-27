import FormalRV.Audit.Gidney2025.Semantic.Composition.ApproxModexp.ScatterBand
import FormalRV.QParamSpec.Hoare.Basis.BasisToCoherent
import FormalRV.QParamSpec.Hoare.FiniteFamilyWriter

/-!
# Spectator-framed `scatterBand` row

This module proves the spectator-framed `scatterBand` row `row`: the rest of the machine is carried
coherently (`Σ z < 2^dim . α(z) * |z⟩_q[0, dim) ⊗ …`) while the mask band goes from `|0⟩` to the uniform
superposition. The proof uses the gadget's own lowered body (`hBandComW`), acting on every family member
through `bandMatW_on_band_zero`. `hfit_of_requires` reads the band's fit from the parsed `requires`, and
`blockAt` and `block` give the row.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.ScatterBandFramed

open scoped BigOperators
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParam.Ex1W (bandMatW bandOverW bandOverW_at bandOverW_off hBandComW
  c_eval_hBandComW bandMatW_on_band_zero sqrt2_half_pow)
open ResourceProof (gDefs)

qparmspec_def row from
  "FormalRV/Audit/Gidney2025/Gidney2025.prog" for "scatterBand"

/-! ### The parsed row -/

def spectBand : Band := .range .q (.lit 0) (.var "dim")
def inW : Writer :=
  (Writer.ketE (.var "z") spectBand).tensor (.ketConst false SemanticProof.sbBand)
def outW : Writer :=
  (Writer.ketE (.var "z") spectBand).tensor (.ketE (.var "s") SemanticProof.sbBand)
def normE : SExpr := (SExpr.amp "α" (.var "z")).div (((SExpr.lit 2).pow (.var "maskBits")).sqrt)
def inKet : Ket := .sum "z" ((SExpr.lit 2).pow (.var "dim")) (.smul (.amp "α" (.var "z")) (.w inW))
def outKet : Ket := .sum "z" ((SExpr.lit 2).pow (.var "dim"))
  (.sum "s" ((SExpr.lit 2).pow (.var "maskBits")) (.smul normE (.w outW)))

theorem row_binders : row.binders = [("α", none)] := rfl
theorem row_assumes : row.assumes = some { ket := inKet } := rfl
theorem row_ensures : row.ensures = some { ket := outKet } := rfl

/-! ### Values and the band -/

structure Vals (dim A M : Nat) (c : Ctx) : Prop where
  hA : c.lookupVar "accBase" = (A : ℂ)
  hM : c.lookupVar "maskBits" = (M : ℂ)
  hd : c.lookupVar "dim" = (dim : ℂ)

theorem Vals.bind {dim A M : Nat} {c : Ctx} (h : Vals dim A M c) (x : String)
    (hx1 : x ≠ "accBase") (hx2 : x ≠ "maskBits") (hx3 : x ≠ "dim") (z : ℂ) :
    Vals dim A M (c.withVar x z) :=
  ⟨by rw [lookupVar_withVar_ne' _ _ _ _ hx1]; exact h.hA,
    by rw [lookupVar_withVar_ne' _ _ _ _ hx2]; exact h.hM,
    by rw [lookupVar_withVar_ne' _ _ _ _ hx3]; exact h.hd⟩

theorem Vals.amp {dim A M : Nat} {c : Ctx} (h : Vals dim A M c) (g : Nat → ℂ) :
    Vals dim A M { c with amps := ("α", g) :: c.amps } := ⟨h.hA, h.hM, h.hd⟩

theorem band_wires (F : Nat) {dim A M : Nat} {c : Ctx} (h : Vals dim A M c) :
    SemanticProof.sbBand.wires gDefs F c = strideWires (A + 1) 3 M := by
  have lo : SExpr.evalF gDefs F c SemanticProof.sbLo = ((A + 1 : Nat) : ℂ) := by
    simp only [SemanticProof.sbLo, evalF_add_any, evalF_var_any, evalF_lit_any, h.hA,
      Nat.cast_add, Nat.cast_one]
  have hi : SExpr.evalF gDefs F c SemanticProof.sbHi = ((A + 1 + 3 * M : Nat) : ℂ) := by
    simp only [SemanticProof.sbHi, evalF_add_any, evalF_mul_any, evalF_var_any,
      evalF_lit_any, h.hA, h.hM, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
    ring
  rw [SemanticProof.sbBand, wires_strided_q gDefs F c _ _ _ (A + 1) (A + 1 + 3 * M) 3 lo hi
    (evalF_lit_any _ _ _ _) (by decide)]
  rw [show A + 1 + 3 * M - (A + 1) + 3 - 1 = 3 * M + 3 - 1 by omega,
    stride_cells M 3 (by decide)]

theorem spect_wires (F : Nat) {dim A M : Nat} {c : Ctx} (h : Vals dim A M c) :
    spectBand.wires gDefs F c = List.range dim := by
  rw [spectBand, wires_range_q gDefs F c _ _ 0 dim (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ h.hd)]
  simp [strideWires]

/-! ### Family members -/

def wire (A : Nat) (i : Nat) : Nat := A + 1 + 3 * i

noncomputable def spect (dim z : Nat) : BasisFn := writeBits (List.range dim) z (fun _ ↦ false)

theorem spect_at (dim z i : Nat) (hi : i < dim) : spect dim z i = z.testBit i := by
  unfold spect; rw [writeBits_range, ite_eq_left hi]

noncomputable def lin (dim A M z : Nat) : BasisFn := bandOverW (spect dim z) (wire A) M 0

noncomputable def lout (dim A M z s : Nat) : BasisFn := bandOverW (spect dim z) (wire A) M s

theorem wire_inj (A M : Nat) : ∀ a b, a < M → b < M → wire A a = wire A b → a = b := by
  intro a b _ _ h; unfold wire at h; omega

theorem band_mem (A M q : Nat) :
    q ∈ strideWires (A + 1) 3 M ↔ ∃ i, i < M ∧ q = wire A i := by
  simp only [strideWires, List.mem_map, List.mem_range, wire]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩

theorem basis_in (F dim A M : Nat) (c : Ctx) (h : Vals dim A M c) (z : Nat) :
    basisOf gDefs F (c.withVar "z" (z : ℂ)) inW (fun _ ↦ false) = lin dim A M z := by
  have hc := h.bind "z" (by decide) (by decide) (by decide) (z : ℂ)
  have hz : toN (SExpr.evalF gDefs F (c.withVar "z" (z : ℂ)) (.var "z")) = z :=
    valN_toN (valN_var _ _ _ _ _ (lookupVar_withVar_shadows _ _ _))
  simp only [inW, basisOf, spect_wires F hc, band_wires F hc, hz]
  funext q
  by_cases hq : ∃ i, i < M ∧ q = wire A i
  · obtain ⟨i, hi, rfl⟩ := hq
    rw [foldl_setAtBit_mem false _ _ _ ((band_mem A M _).mpr ⟨i, hi, rfl⟩), lin,
      bandOverW_at _ _ _ M i hi (wire_inj A M), Nat.zero_testBit]
  · rw [foldl_setAtC_notMem false _ _ _ (fun q' hq' he ↦ hq (by
      subst he; exact (band_mem A M _).mp hq')), lin,
      bandOverW_off _ _ _ M q (fun i hi he ↦ hq ⟨i, hi, he⟩)]
    rfl

theorem basis_out (F dim A M : Nat) (c : Ctx) (h : Vals dim A M c) (z s : Nat) :
    basisOf gDefs F ((c.withVar "z" (z : ℂ)).withVar "s" (s : ℂ)) outW (fun _ ↦ false) =
      lout dim A M z s := by
  have hc := (h.bind "z" (by decide) (by decide) (by decide) (z : ℂ)).bind "s" (by decide)
    (by decide) (by decide) (s : ℂ)
  have hz : toN (SExpr.evalF gDefs F ((c.withVar "z" (z : ℂ)).withVar "s" (s : ℂ))
      (.var "z")) = z :=
    valN_toN (valN_var _ _ _ _ _ (by
      rw [lookupVar_withVar_ne' _ _ _ _ (by decide), lookupVar_withVar_shadows]))
  have hs : toN (SExpr.evalF gDefs F ((c.withVar "z" (z : ℂ)).withVar "s" (s : ℂ))
      (.var "s")) = s :=
    valN_toN (valN_var _ _ _ _ _ (lookupVar_withVar_shadows _ _ _))
  simp only [outW, basisOf, spect_wires F hc, band_wires F hc, hz, hs]
  funext q
  by_cases hq : ∃ i, i < M ∧ q = wire A i
  · obtain ⟨i, hi, rfl⟩ := hq
    have e := writeBits_stride_at (A + 1) 3 s (by decide) M
      (writeBits (List.range dim) z (fun _ ↦ false)) i hi
    rw [show A + 1 + 3 * i = wire A i from rfl] at e
    rw [e, lout, bandOverW_at _ _ _ M i hi (wire_inj A M)]
  · rw [writeBits_stride_off (A + 1) 3 s M _ q (fun i hi he ↦ hq ⟨i, hi, he⟩), lout,
      bandOverW_off _ _ _ M q (fun i hi he ↦ hq ⟨i, hi, he⟩)]
    rfl

theorem lin_band (dim A M z : Nat) (i : Nat) (hi : i < M) :
    lin dim A M z (wire A i) = false := by
  rw [lin, bandOverW_at _ _ _ M i hi (wire_inj A M), Nat.zero_testBit]

theorem over_lin (dim A M z s : Nat) :
    bandOverW (lin dim A M z) (wire A) M s = lout dim A M z s := by
  funext q
  by_cases hq : ∃ i, i < M ∧ q = wire A i
  · obtain ⟨i, hi, rfl⟩ := hq
    rw [bandOverW_at _ _ _ M i hi (wire_inj A M), lout,
      bandOverW_at _ _ _ M i hi (wire_inj A M)]
  · have hoff : ∀ i, i < M → q ≠ wire A i := fun i hi he ↦ hq ⟨i, hi, he⟩
    rw [bandOverW_off _ _ _ M q hoff, lin, bandOverW_off _ _ _ M q hoff, lout,
      bandOverW_off _ _ _ M q hoff]

/-! ### The two family columns -/

theorem vec_in (F dim A M : Nat) (c : Ctx) (h : Vals dim A M c) :
    Ket.toVec gDefs F c dim inKet =
      ∑ z ∈ Finset.range (2 ^ dim), c.lookupAmp "α" z • f_to_vec dim (lin dim A M z) := by
  rw [inKet, toVec_sum_amp _ _ _ _ _ _ _ _ rfl,
    valN_toN (valN_pow gDefs F c _ _ 2 dim (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ h.hd)),
    ← finset_range_sum_eq_list]
  exact Finset.sum_congr rfl (fun z _ ↦ by rw [basis_in F dim A M c h z])

theorem vec_out (F dim A M : Nat) (c : Ctx) (h : Vals dim A M c) :
    Ket.toVec gDefs F c dim outKet =
      ∑ z ∈ Finset.range (2 ^ dim), ∑ s ∈ Finset.range (2 ^ M),
        (c.lookupAmp "α" z / (Real.sqrt ((2 : ℝ) ^ M) : ℂ)) •
          f_to_vec dim (lout dim A M z s) := by
  rw [outKet, FiniteFamilyWriter.sum_toVec _ _ _ _ _ _ _ _
    (valN_pow gDefs F c _ _ 2 dim (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ h.hd))]
  refine Finset.sum_congr rfl (fun z _ ↦ ?_)
  have hz := h.bind "z" (by decide) (by decide) (by decide) (z : ℂ)
  rw [FiniteFamilyWriter.sum_toVec _ _ _ _ _ _ _ _
    (valN_pow gDefs F _ _ _ 2 M (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hz.hM))]
  refine Finset.sum_congr rfl (fun s _ ↦ ?_)
  have hzs := hz.bind "s" (by decide) (by decide) (by decide) (s : ℂ)
  rw [toVec_smul, toVec_of_isBasis _ _ _ _ _ rfl, basis_out F dim A M c h z s]
  congr 1
  have hzv : toN (SExpr.evalF gDefs F ((c.withVar "z" (z : ℂ)).withVar "s" (s : ℂ))
      (.var "z")) = z :=
    valN_toN (valN_var _ _ _ _ _ (by
      rw [lookupVar_withVar_ne' _ _ _ _ (by decide), lookupVar_withVar_shadows]))
  rw [normE, evalF_div_any, evalF_amp, hzv, evalF_sqrt_any,
    valN_pow gDefs F _ _ _ 2 M (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hzs.hM), Complex.natCast_re]
  simp [Ctx.withVar, Ctx.lookupAmp]

/-! ### The body on the family -/

theorem hband_in (dim A M : Nat) (hfit : ∀ i, i < M → wire A i < dim) (a : Nat → ℂ) :
    bandMatW dim (wire A) M *
        (∑ z ∈ Finset.range (2 ^ dim), a z • f_to_vec dim (lin dim A M z)) =
      ∑ z ∈ Finset.range (2 ^ dim), ∑ s ∈ Finset.range (2 ^ M),
        (a z / (Real.sqrt ((2 : ℝ) ^ M) : ℂ)) • f_to_vec dim (lout dim A M z s) := by
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl (fun z _ ↦ ?_)
  rw [Matrix.mul_smul, bandMatW_on_band_zero dim (lin dim A M z) (wire A) M hfit
    (wire_inj A M) (fun i hi ↦ lin_band dim A M z i hi), sqrt2_half_pow, smul_smul,
    Finset.smul_sum]
  refine Finset.sum_congr rfl (fun s _ ↦ ?_)
  rw [over_lin]
  congr 1
  ring


/-! ### Every wire is named -/

theorem wires_in (F dim A M : Nat) (c : Ctx) (h : Vals dim A M c) :
    restWires dim (Ket.wires gDefs F c inKet) = [] := by
  unfold restWires
  rw [List.filter_eq_nil_iff]
  intro q hq
  rw [List.mem_range] at hq
  simp only [decide_eq_true_eq, not_not]
  simp only [inKet, Ket.wires, List.mem_flatMap]
  refine ⟨0, ?_, ?_⟩
  · simp only [valN_toN (valN_pow gDefs F c _ _ 2 dim (evalF_lit_any _ _ _ _)
      (valN_var _ _ _ _ _ h.hd)), List.bind_eq_flatMap, List.pure_def, List.mem_flatMap,
      List.mem_range, List.mem_singleton]
    exact ⟨0, Nat.two_pow_pos _, by simp⟩
  · simp only [inW, Writer.wires, List.mem_append]
    left
    rw [spect_wires F (h.bind "z" (by decide) (by decide) (by decide) 0)]
    exact List.mem_range.mpr hq

theorem wires_out (F dim A M : Nat) (c : Ctx) (h : Vals dim A M c) :
    restWires dim (Ket.wires gDefs F c outKet) = [] := by
  unfold restWires
  rw [List.filter_eq_nil_iff]
  intro q hq
  rw [List.mem_range] at hq
  simp only [decide_eq_true_eq, not_not]
  simp only [outKet, Ket.wires, List.mem_flatMap]
  have hz := h.bind "z" (by decide) (by decide) (by decide) 0
  refine ⟨0, ?_, 0, ?_, ?_⟩
  · simp only [valN_toN (valN_pow gDefs F c _ _ 2 dim (evalF_lit_any _ _ _ _)
      (valN_var _ _ _ _ _ h.hd)), List.bind_eq_flatMap, List.pure_def, List.mem_flatMap,
      List.mem_range, List.mem_singleton]
    exact ⟨0, Nat.two_pow_pos _, by simp⟩
  · simp only [valN_toN (valN_pow gDefs F _ _ _ 2 M (evalF_lit_any _ _ _ _)
      (valN_var _ _ _ _ _ hz.hM)), List.bind_eq_flatMap, List.pure_def, List.mem_flatMap,
      List.mem_range, List.mem_singleton]
    exact ⟨0, Nat.two_pow_pos _, by simp⟩
  · simp only [outW, Writer.wires, List.mem_append]
    left
    rw [spect_wires F (hz.bind "s" (by decide) (by decide) (by decide) 0)]
    exact List.mem_range.mpr hq

/-! ### The requires and the row -/

theorem hfit_of_requires (F dim A M : Nat) (c : Ctx) (h : Vals dim A M c)
    (hr : SProp'.holds gDefs F c row.requires) : ∀ i, i < M → wire A i < dim := by
  change SProp'.holds gDefs F c (.and (.cmp .lt (.lit 0) (.var "maskBits"))
    (.allLt "k" (.var "maskBits") (.cmp .lt
      (.add (.add (.var "accBase") (.mul (.lit 3) (.var "k"))) (.lit 1))
      (.var "dim")))) at hr
  intro i hi
  have hh := hr.2 i (by simpa only [evalF_var_any, h.hM, toN_natCast] using! hi)
  have hk := h.bind "k" (by decide) (by decide) (by decide) (i : ℂ)
  have hki : (c.withVar "k" (i : ℂ)).lookupVar "k" = (i : ℂ) := lookupVar_withVar_shadows _ _ _
  have he : SExpr.evalF gDefs F (c.withVar "k" (i : ℂ))
      (.add (.add (.var "accBase") (.mul (.lit 3) (.var "k"))) (.lit 1)) =
        ((A + 3 * i + 1 : Nat) : ℂ) :=
    evalF_add_nat _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hk.hA)
      (evalF_mul_nat _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hki)))
      (evalF_lit_any _ _ _ _)
  simp only [SProp'.holds, CmpOp.rel, he, evalF_var_any, hk.hd, toI_natCast] at hh
  unfold wire
  omega

/-- The row at one amplitude table, from the gadget's lowered body. -/
theorem blockAt (F dim A M : Nat) (c : Ctx) (h : Vals dim A M c)
    (hfit : ∀ i, i < M → wire A i < dim) :
    BlockAt row gDefs F c dim (hBandComW dim (wire A) M) := by
  intro ρ hρ
  change satisfiesKetStab gDefs F c dim inKet ρ at hρ
  rw [satisfiesKetStab_eq_full _ _ _ _ _ _ (wires_in F dim A M c h), vec_in F dim A M c h] at hρ
  change satisfiesKetStab gDefs F c dim outKet _
  apply satisfiesKetStab_of_eq
  rw [hρ, c_eval_hBandComW, vec_out F dim A M c h, ← hband_in dim A M hfit]
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- The spectator-framed `scatterBand` row at its lowered body. -/
theorem block (F dim A M : Nat) (c : Ctx) (h : Vals dim A M c) :
    Block row gDefs F c dim (hBandComW dim (fun i ↦ A + 1 + 3 * i) M) := by
  unfold Block
  rw [row_binders]
  intro α hr
  have hc := h.amp α
  exact blockAt F dim A M _ hc (hfit_of_requires F dim A M _ hc hr)

#verify_clean vec_in
#verify_clean vec_out
#verify_clean hband_in
#verify_clean block

end FormalRV.Audit.Gidney2025.ScatterBandFramed
