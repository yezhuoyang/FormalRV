import FormalRV.Audit.Gidney2025.Semantic.Composition.ScatterBandFramed
import FormalRV.Audit.Gidney2025.Semantic.Readout.Fourier.HoareQftStageContract
import FormalRV.Audit.Gidney2025.Semantic.Loops.Loop3.Coherent.HoareLoop3CohMxRows
import FormalRV.QParamSpec.Basis.BasisAct
import FormalRV.QParamSpec.Hoare.SourceRows

/-!
# The spectator-framed `gQftStage` row

This module proves the spectator-framed `gQftStage` given row at its lowered body (`source_row`). The rest
of the machine is carried coherently as a family `Σ z Σ s α(z + 2^dim*s) …` whose stage wire holds `|±⟩_s`.
The row is a `given` row on the stage's record: the record is classical after the stage, and the branch that
read `r` is `Σ z α(z + 2^dim*r) |z⟩ ⊗ |r⟩_stage ⊗ |r⟩_record` (not normalized). The proof runs on the
gadget's lowered body `H; writeCell`: `H` turns each member's `|±⟩_s` into `|s⟩`, and the measurement keeps
only the pairs that agree on the stage wire.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.QftStageFramed

open scoped BigOperators
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge (writeCell)
open ResourceProof (gDefs)
open HoareReadoutContracts (evalF_div_any)
open HoareQftMeasureValues (evalF_sqrt evalF_omega)
open ScatterBandFramed (spectBand spect)
open HoareQftStageContract (RowCtx names Geometry stageWire recordWire recordSlot stageCom
  stage_wires record_wires slot_wires geometry_of_requires sqrt_two_ne_zero)
open HoareLoop3Coherent (keyL keyBranch keyBranch_superOf classical_of_keyed_sum)

qparmspec_def row from
  "FormalRV/Audit/Gidney2025/Gidney2025.prog" for "gQftStage"

/-! ### The parsed row -/

def idxE (b : String) : SExpr :=
  (SExpr.var "z").add (((SExpr.lit 2).pow (.var "dim")).mul (.var b))
def ampIn : SExpr :=
  ((SExpr.amp "α" (idxE "s")).mul (SExpr.omega ((SExpr.var "s").mul (.var "x")) (.lit 2))).div
    ((SExpr.lit 2).sqrt)
def inW : Writer :=
  ((Writer.ketE (.var "z") spectBand).tensor (.ketE (.var "x") stageWire)).tensor
    (.ketConst false recordWire)
def inKet : Ket := .sum "z" ((SExpr.lit 2).pow (.var "dim"))
  (.sum "s" (.lit 2) (.sum "x" (.lit 2) (.smul ampIn (.w inW))))
def outW : Writer :=
  ((Writer.ketE (.var "z") spectBand).tensor (.ketE (.var "r") stageWire)).tensor
    (.ketE (.var "r") recordWire)
def outKet : Ket := .sum "z" ((SExpr.lit 2).pow (.var "dim"))
  (.smul (.amp "α" (idxE "r")) (.w outW))

theorem row_binders : row.binders = [("r", some (.lit 2)), ("α", none)] := rfl
theorem row_assumes : row.assumes = some { ket := inKet } := rfl
theorem row_ensures : row.ensures = some { ket := outKet } := rfl
theorem row_given : row.given = some (recordSlot, .var "r") := rfl

/-! ### Labels and the two family columns -/

/-- a member before the stage: `z`, the stage wire `b`, a clean record -/
noncomputable def inLab (dim q mb z : Nat) (b : Bool) : BasisFn :=
  update (update (spect dim z) q b) mb false

/-- a member after the stage: `z`, the stage wire and the record both `b` -/
noncomputable def outLab (dim q mb z : Nat) (b : Bool) : BasisFn :=
  update (update (spect dim z) q b) mb b

/-- `ω(s*x, 2)` -/
noncomputable def om (s x : Nat) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((s * x : Nat) : ℂ) / 2)

noncomputable def vin (dim q mb : Nat) (a : Nat → ℂ) : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ :=
  ∑ z ∈ Finset.range (2 ^ dim), ∑ s ∈ Finset.range 2, ∑ x ∈ Finset.range 2,
    (a (z + 2 ^ dim * s) * om s x / ((Real.sqrt 2 : ℝ) : ℂ)) •
      f_to_vec dim (inLab dim q mb z (x.testBit 0))

noncomputable def vmid (dim q mb : Nat) (a : Nat → ℂ) : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ :=
  ∑ z ∈ Finset.range (2 ^ dim), ∑ s ∈ Finset.range 2,
    a (z + 2 ^ dim * s) • f_to_vec dim (inLab dim q mb z (s.testBit 0))

noncomputable def uvec (dim q mb : Nat) (a : Nat → ℂ) (m : Nat) :
    Matrix (Fin (2 ^ dim)) (Fin 1) ℂ :=
  ∑ z ∈ Finset.range (2 ^ dim), a (z + 2 ^ dim * m) • f_to_vec dim (outLab dim q mb z (m.testBit 0))

theorem writeBits_one (q x : Nat) (f : BasisFn) :
    writeBits [q] x f = update f q (x.testBit 0) := by
  show setAt f q (x.testBit 0) = _
  exact setAt_eq_update _ _ _

theorem spect_wires (F : Nat) {v : String → Nat} {c : Ctx} (hc : RowCtx v c) :
    spectBand.wires gDefs F c = List.range (v "dim") := by
  rw [spectBand, wires_range_q gDefs F c _ _ 0 (v "dim") (valN_lit _ _ _ _)
    (valN_var _ _ _ _ _ (hc.values _ (by simp [names])))]
  simp [strideWires]

theorem basis_in (F : Nat) (v : String → Nat) (c : Ctx) (hc : RowCtx v c) (z x : Nat)
    (hz : c.lookupVar "z" = (z : ℂ)) (hx : c.lookupVar "x" = (x : ℂ)) :
    basisOf gDefs F c inW (fun _ ↦ false) =
      inLab (v "dim") (v "base" + v "k") (v "mb") z (x.testBit 0) := by
  simp only [inW, basisOf, spect_wires F hc, stage_wires F v c hc, record_wires F v c hc,
    valN_toN (valN_var _ _ _ _ _ hz), valN_toN (valN_var _ _ _ _ _ hx), writeBits_one]
  show setAt _ (v "mb") false = _
  rw [setAt_eq_update]
  rfl

theorem basis_out (F : Nat) (v : String → Nat) (c : Ctx) (hc : RowCtx v c) (z r : Nat)
    (hz : c.lookupVar "z" = (z : ℂ)) (hr : c.lookupVar "r" = (r : ℂ)) :
    basisOf gDefs F c outW (fun _ ↦ false) =
      outLab (v "dim") (v "base" + v "k") (v "mb") z (r.testBit 0) := by
  simp only [outW, basisOf, spect_wires F hc, stage_wires F v c hc, record_wires F v c hc,
    valN_toN (valN_var _ _ _ _ _ hz), valN_toN (valN_var _ _ _ _ _ hr), writeBits_one]
  rfl

theorem idx_val (F : Nat) (v : String → Nat) (c : Ctx) (hc : RowCtx v c) (b : String)
    (z s : Nat) (hz : c.lookupVar "z" = (z : ℂ)) (hs : c.lookupVar b = (s : ℂ)) :
    toN (SExpr.evalF gDefs F c (idxE b)) = z + 2 ^ v "dim" * s :=
  valN_toN (valN_add _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hz)
    (valN_mul _ _ _ _ _ _ _ (valN_pow gDefs F c _ _ 2 (v "dim") (valN_lit _ _ _ _)
      (valN_var _ _ _ _ _ (hc.values _ (by simp [names])))) (valN_var _ _ _ _ _ hs)))

theorem amp_in (F : Nat) (v : String → Nat) (c : Ctx) (hc : RowCtx v c) (z s x : Nat)
    (hz : c.lookupVar "z" = (z : ℂ)) (hs : c.lookupVar "s" = (s : ℂ))
    (hx : c.lookupVar "x" = (x : ℂ)) :
    SExpr.evalF gDefs F c ampIn =
      c.lookupAmp "α" (z + 2 ^ v "dim" * s) * om s x / ((Real.sqrt 2 : ℝ) : ℂ) := by
  have hsx : SExpr.evalF gDefs F c ((SExpr.var "s").mul (.var "x")) = ((s * x : Nat) : ℂ) :=
    valN_mul _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hs) (valN_var _ _ _ _ _ hx)
  have h2 : SExpr.evalF gDefs F c (.lit 2) = ((2 : Nat) : ℂ) := valN_lit _ _ _ _
  have h2' : ((2 : Nat) : ℂ) ≠ 0 := by norm_num
  rw [ampIn, evalF_div_any, evalF_mul_any, evalF_amp, idx_val F v c hc "s" z s hz hs,
    evalF_omega, hsx, h2, if_neg h2', evalF_sqrt, h2, om]
  norm_num

theorem vec_in (F : Nat) (v : String → Nat) (c : Ctx) (hc : RowCtx v c) :
    Ket.toVec gDefs F c (v "dim") inKet =
      vin (v "dim") (v "base" + v "k") (v "mb") (c.lookupAmp "α") := by
  rw [inKet, FiniteFamilyWriter.sum_toVec _ _ _ _ _ _ _ _
    (valN_pow gDefs F c _ _ 2 (v "dim") (valN_lit _ _ _ _)
      (valN_var _ _ _ _ _ (hc.values _ (by simp [names]))))]
  refine Finset.sum_congr rfl (fun z _ ↦ ?_)
  rw [FiniteFamilyWriter.sum_toVec _ _ _ _ _ _ _ _ (valN_lit _ _ _ 2)]
  refine Finset.sum_congr rfl (fun s _ ↦ ?_)
  rw [FiniteFamilyWriter.sum_toVec _ _ _ _ _ _ _ _ (valN_lit _ _ _ 2)]
  refine Finset.sum_congr rfl (fun x _ ↦ ?_)
  have hc3 := ((hc.bind "z" (by simp [names]) (z : ℂ)).bind "s" (by simp [names]) (s : ℂ)).bind
    "x" (by simp [names]) (x : ℂ)
  have hz : (((c.withVar "z" (z : ℂ)).withVar "s" (s : ℂ)).withVar "x" (x : ℂ)).lookupVar "z" =
      (z : ℂ) := by simp [Ctx.withVar, Ctx.lookupVar]
  have hs : (((c.withVar "z" (z : ℂ)).withVar "s" (s : ℂ)).withVar "x" (x : ℂ)).lookupVar "s" =
      (s : ℂ) := by simp [Ctx.withVar, Ctx.lookupVar]
  have hx : (((c.withVar "z" (z : ℂ)).withVar "s" (s : ℂ)).withVar "x" (x : ℂ)).lookupVar "x" =
      (x : ℂ) := by simp [Ctx.withVar, Ctx.lookupVar]
  rw [toVec_smul, toVec_of_isBasis _ _ _ _ _ rfl, basis_in F v _ hc3 z x hz hx,
    amp_in F v _ hc3 z s x hz hs hx]
  rfl

theorem vec_out (F : Nat) (v : String → Nat) (c : Ctx) (hc : RowCtx v c) (r : Nat)
    (hr : c.lookupVar "r" = (r : ℂ)) :
    Ket.toVec gDefs F c (v "dim") outKet =
      uvec (v "dim") (v "base" + v "k") (v "mb") (c.lookupAmp "α") r := by
  rw [outKet, FiniteFamilyWriter.sum_toVec _ _ _ _ _ _ _ _
    (valN_pow gDefs F c _ _ 2 (v "dim") (valN_lit _ _ _ _)
      (valN_var _ _ _ _ _ (hc.values _ (by simp [names]))))]
  refine Finset.sum_congr rfl (fun z _ ↦ ?_)
  have hc1 := hc.bind "z" (by simp [names]) (z : ℂ)
  have hz : (c.withVar "z" (z : ℂ)).lookupVar "z" = (z : ℂ) := by
    simp [Ctx.withVar, Ctx.lookupVar]
  have hr' : (c.withVar "z" (z : ℂ)).lookupVar "r" = (r : ℂ) := by
    rw [lookupVar_withVar_ne' _ _ _ _ (by decide)]; exact hr
  rw [toVec_smul, toVec_of_isBasis _ _ _ _ _ rfl, basis_out F v _ hc1 z r hz hr', evalF_amp,
    idx_val F v _ hc1 "r" z r hz hr']
  rfl

/-! ### Every wire is named -/

theorem wires_in (F : Nat) (v : String → Nat) (c : Ctx) (hc : RowCtx v c) :
    restWires (v "dim") (Ket.wires gDefs F c inKet) = [] := by
  unfold restWires
  rw [List.filter_eq_nil_iff]
  intro q hq
  rw [List.mem_range] at hq
  simp only [decide_eq_true_eq, not_not]
  simp only [inKet, Ket.wires, List.mem_flatMap]
  refine ⟨0, ?_, 0, ?_, 0, ?_, ?_⟩
  · simp only [valN_toN (valN_pow gDefs F c _ _ 2 (v "dim") (valN_lit _ _ _ _)
      (valN_var _ _ _ _ _ (hc.values _ (by simp [names])))), List.bind_eq_flatMap,
      List.pure_def, List.mem_flatMap, List.mem_range, List.mem_singleton]
    exact ⟨0, Nat.two_pow_pos _, by simp⟩
  · simp only [valN_toN (valN_lit gDefs F _ 2), List.bind_eq_flatMap, List.pure_def,
      List.mem_flatMap, List.mem_range, List.mem_singleton]
    exact ⟨0, by decide, by simp⟩
  · simp only [valN_toN (valN_lit gDefs F _ 2), List.bind_eq_flatMap, List.pure_def,
      List.mem_flatMap, List.mem_range, List.mem_singleton]
    exact ⟨0, by decide, by simp⟩
  · simp only [inW, Writer.wires, List.mem_append]
    left; left
    rw [spect_wires F (((hc.bind "z" (by simp [names]) 0).bind "s" (by simp [names]) 0).bind
      "x" (by simp [names]) 0)]
    exact List.mem_range.mpr hq

theorem wires_out (F : Nat) (v : String → Nat) (c : Ctx) (hc : RowCtx v c) :
    restWires (v "dim") (Ket.wires gDefs F c outKet) = [] := by
  unfold restWires
  rw [List.filter_eq_nil_iff]
  intro q hq
  rw [List.mem_range] at hq
  simp only [decide_eq_true_eq, not_not]
  simp only [outKet, Ket.wires, List.mem_flatMap]
  refine ⟨0, ?_, ?_⟩
  · simp only [valN_toN (valN_pow gDefs F c _ _ 2 (v "dim") (valN_lit _ _ _ _)
      (valN_var _ _ _ _ _ (hc.values _ (by simp [names])))), List.bind_eq_flatMap,
      List.pure_def, List.mem_flatMap, List.mem_range, List.mem_singleton]
    exact ⟨0, Nat.two_pow_pos _, by simp⟩
  · simp only [outW, Writer.wires, List.mem_append]
    left; left
    rw [spect_wires F (hc.bind "z" (by simp [names]) 0)]
    exact List.mem_range.mpr hq

/-! ### The body on the family -/

theorem om_zero (x : Nat) : om 0 x = 1 := by simp [om]

theorem om_one_zero : om 1 0 = 1 := by simp [om]

theorem om_one_one : om 1 1 = -1 := by
  rw [om, show 2 * (Real.pi : ℂ) * Complex.I * ((1 * 1 : Nat) : ℂ) / 2 =
    (Real.pi : ℂ) * Complex.I by push_cast; ring]
  exact Complex.exp_pi_mul_I

/-- `H` turns a member's `|±⟩_s` into `|s⟩`, on any background. -/
theorem had_pair (dim q : Nat) (hq : q < dim) (g : BasisFn) (s : Nat) (hs : s < 2) (A : ℂ) :
    uc_eval (BaseUCom.H q : BaseUCom dim) *
        (∑ x ∈ Finset.range 2, (A * om s x / ((Real.sqrt 2 : ℝ) : ℂ)) •
          f_to_vec dim (update g q (x.testBit 0))) =
      A • f_to_vec dim (update g q (s.testBit 0)) := by
  have hne := sqrt_two_ne_zero
  have t0 : Nat.testBit 0 0 = false := rfl
  have t1 : Nat.testBit 1 0 = true := rfl
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Matrix.mul_add,
    Matrix.mul_smul, FormalRV.QParam.Ex1.uc_eval_H_eq_pad, f_to_vec_H_proved dim q hq,
    update_eq, update_idem, t0, t1]
  interval_cases s
  · simp only [om_zero, t0, smul_add, smul_smul, Bool.false_eq_true, if_false, if_true]
    match_scalars <;> field_simp <;> ring
  · simp only [om_one_zero, om_one_one, t1, smul_add, smul_smul, Bool.false_eq_true, if_false,
      if_true]
    match_scalars <;> field_simp <;> ring

theorem inLab_swap (dim q mb z : Nat) (hne : q ≠ mb) (b : Bool) :
    inLab dim q mb z b = update (update (spect dim z) mb false) q b :=
  update_comm _ _ _ _ _ hne

theorem inLab_q (dim q mb z : Nat) (hne : q ≠ mb) (b : Bool) : inLab dim q mb z b q = b := by
  rw [inLab, update_neq _ _ _ _ hne, update_eq]

theorem hadamard_vin (dim q mb : Nat) (hq : q < dim) (hne : q ≠ mb) (a : Nat → ℂ) :
    uc_eval (BaseUCom.H q : BaseUCom dim) * vin dim q mb a = vmid dim q mb a := by
  unfold vin vmid
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl (fun z _ ↦ ?_)
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl (fun s hs ↦ ?_)
  simp only [inLab_swap dim q mb z hne]
  exact had_pair dim q hq _ s (Finset.mem_range.mp hs) _

theorem proj_vmid (dim q mb : Nat) (hq : q < dim) (hne : q ≠ mb) (a : Nat → ℂ) (b : Bool) :
    BaseUCom.proj q dim b * vmid dim q mb a =
      ∑ z ∈ Finset.range (2 ^ dim),
        a (z + 2 ^ dim * (if b then 1 else 0)) • f_to_vec dim (inLab dim q mb z b) := by
  unfold vmid
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl (fun z _ ↦ ?_)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Matrix.mul_add,
    Matrix.mul_smul, f_to_vec_proj dim q hq, inLab_q dim q mb z hne]
  cases b <;> simp

theorem x_inLab (dim q mb z : Nat) (hmb : mb < dim) :
    uc_eval (BaseUCom.X mb : BaseUCom dim) * f_to_vec dim (inLab dim q mb z true) =
      f_to_vec dim (outLab dim q mb z true) := by
  rw [f_to_vec_X_uc_eval dim mb hmb, inLab, update_eq, update_idem]
  rfl

theorem p1_vmid (dim q mb : Nat) (hq : q < dim) (hmb : mb < dim) (hne : q ≠ mb)
    (a : Nat → ℂ) :
    uc_eval (BaseUCom.X mb : BaseUCom dim) * (BaseUCom.proj q dim true * vmid dim q mb a) =
      uvec dim q mb a 1 := by
  rw [proj_vmid dim q mb hq hne a true, Matrix.mul_sum, uvec]
  refine Finset.sum_congr rfl (fun z _ ↦ ?_)
  rw [Matrix.mul_smul, x_inLab dim q mb z hmb]
  rfl

theorem p0_vmid (dim q mb : Nat) (hq : q < dim) (hne : q ≠ mb) (a : Nat → ℂ) :
    BaseUCom.proj q dim false * vmid dim q mb a = uvec dim q mb a 0 := by
  rw [proj_vmid dim q mb hq hne a false, uvec]
  rfl

/-- The stage's channel on the family: the two readings, each a coherent family. -/
theorem channel (dim q mb : Nat) (hq : q < dim) (hmb : mb < dim) (hne : q ≠ mb)
    (a : Nat → ℂ) :
    c_eval (stageCom dim q mb) (vin dim q mb a * (vin dim q mb a)ᴴ) =
      uvec dim q mb a 1 * (uvec dim q mb a 1)ᴴ + uvec dim q mb a 0 * (uvec dim q mb a 0)ᴴ := by
  rw [← p1_vmid dim q mb hq hmb hne a, ← p0_vmid dim q mb hq hne a,
    ← hadamard_vin dim q mb hq hne a]
  simp only [stageCom, writeCell, c_eval_useq, c_eval_embedU, c_eval_meas, c_eval_skip,
    Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-! ### Records -/

noncomputable def T (dim q mb : Nat) (a : Nat → ℂ) (m : Nat) : DensityMat dim :=
  uvec dim q mb a m * (uvec dim q mb a m)ᴴ

theorem T_superOf (dim q mb : Nat) (a : Nat → ℂ) (m : Nat) :
    T dim q mb a m = superOf dim (Finset.range (2 ^ dim)) (fun z ↦ a (z + 2 ^ dim * m))
      (fun z ↦ outLab dim q mb z (m.testBit 0)) :=
  (FormalRV.QParamSpec.BasisTransport.superOf_eq_ket dim _ _ _).symm

theorem keyL_outLab (dim q mb z m : Nat) (hm : m < 2) :
    keyL [mb] (outLab dim q mb z (m.testBit 0)) = m := by
  interval_cases m <;> simp [keyL, bitWord, outLab]

theorem keyBranch_T (dim q mb : Nat) (hmb : mb < dim) (a : Nat → ℂ) (m k : Nat) (hm : m < 2)
    (hk : k < 2) : keyBranch dim [mb] k (T dim q mb a m) = if k = m then T dim q mb a m else 0 := by
  rw [T_superOf]
  exact keyBranch_superOf [mb] (by simpa using hmb) _ _ _ m
    (fun z _ ↦ keyL_outLab dim q mb z m hm) k (by simpa using hk)

theorem keyBranch_add (dim : Nat) (ws : List Nat) (k : Nat) (X Y : DensityMat dim) :
    keyBranch dim ws k (X + Y) = keyBranch dim ws k X + keyBranch dim ws k Y := by
  unfold keyBranch
  rw [Matrix.mul_add, Matrix.add_mul]

theorem classical_T (dim q mb : Nat) (hmb : mb < dim) (a : Nat → ℂ) :
    ClassicalOnWires dim [mb] (T dim q mb a 1 + T dim q mb a 0) := by
  have h := classical_of_keyed_sum [mb] 1 rfl (fun m ↦ T dim q mb a m.val)
    (fun m k hk ↦ keyBranch_T dim q mb hmb a m.val k m.isLt (by simpa using hk))
  have hs : (∑ m : Fin (2 ^ 1), T dim q mb a m.val) = T dim q mb a 1 + T dim q mb a 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun m ↦ T dim q mb a m) (2 ^ 1)]
    norm_num [Finset.sum_range_succ, add_comm]
  rwa [hs] at h

theorem select_T (dim q mb : Nat) (hmb : mb < dim) (a : Nat → ℂ) (r : Nat) (hr : r < 2) :
    keyBranch dim [mb] r (T dim q mb a 1 + T dim q mb a 0) = T dim q mb a r := by
  rw [keyBranch_add, keyBranch_T dim q mb hmb a 1 r (by decide) hr,
    keyBranch_T dim q mb hmb a 0 r (by decide) hr]
  interval_cases r <;> simp

/-! ### The row -/

theorem rowAt (F : Nat) (v : String → Nat) (c : Ctx) (hc : RowCtx v c) (hg : Geometry v)
    (r : Nat) (hr2 : r < 2) (hr : c.lookupVar "r" = (r : ℂ)) :
    RecordRows.At row.given row gDefs F c (v "dim")
      (stageCom (v "dim") (v "base" + v "k") (v "mb")) := by
  rw [row_given]
  refine ⟨⟨_, row_assumes, rfl⟩, fun ρ hρ ↦ ?_⟩
  have hin : satisfiesKetStab gDefs F c (v "dim") inKet ρ := by
    have h := hρ.1
    rw [row_assumes] at h
    exact h
  rw [satisfiesKetStab_eq_full _ _ _ _ _ _ (wires_in F v c hc), vec_in F v c hc] at hin
  rw [hin, channel _ _ _ hg.wire_fit hg.record_fit hg.separated]
  refine ⟨⟨_, row_ensures, rfl⟩, ?_, ?_⟩
  · rw [slot_wires F v c hc hg.records_after]
    exact classical_T _ _ _ hg.record_fit _
  · have hsel : selectedRecord gDefs F c (v "dim") (recordSlot, .var "r")
        (T (v "dim") (v "base" + v "k") (v "mb") (c.lookupAmp "α") 1 +
          T (v "dim") (v "base" + v "k") (v "mb") (c.lookupAmp "α") 0) =
        keyBranch (v "dim") [v "mb"] r
          (T (v "dim") (v "base" + v "k") (v "mb") (c.lookupAmp "α") 1 +
            T (v "dim") (v "base" + v "k") (v "mb") (c.lookupAmp "α") 0) := by
      simp only [selectedRecord, keyBranch, slot_wires F v c hc hg.records_after,
        valN_toN (valN_var _ _ _ _ _ hr)]
    change StateAssertionHolds gDefs F c (v "dim") row.ensures (selectedRecord gDefs F c
      (v "dim") (recordSlot, .var "r") (T (v "dim") (v "base" + v "k") (v "mb")
        (c.lookupAmp "α") 1 + T (v "dim") (v "base" + v "k") (v "mb") (c.lookupAmp "α") 0))
    rw [hsel, select_T _ _ _ hg.record_fit _ r hr2, row_ensures]
    refine ⟨?_, fun p hp ↦ (List.not_mem_nil hp).elim⟩
    change satisfiesKetStab gDefs F c (v "dim") outKet _
    rw [satisfiesKetStab_eq_full _ _ _ _ _ _ (wires_out F v c hc), vec_out F v c hc r hr]
    rfl

/-- The spectator-framed `gQftStage` given row at its lowered body. -/
theorem source_row (F : Nat) (v : String → Nat) (c : Ctx) (hc : RowCtx v c) :
    SourceRow row gDefs F c (v "dim") (stageCom (v "dim") (v "base" + v "k") (v "mb")) := by
  unfold SourceRow RecordRows.Row
  rw [row_binders]
  intro r hr α hreq
  have hcr := hc.bind "r" (by simp [names]) ((r : Nat) : ℂ)
  have hca : RowCtx v { c.withVar "r" ((r : Nat) : ℂ) with
      amps := ("α", α) :: (c.withVar "r" ((r : Nat) : ℂ)).amps } :=
    ⟨hcr.values, hcr.record_base⟩
  have hr2 : r < 2 := by rwa [valN_toN (valN_lit _ _ _ _)] at hr
  exact rowAt F v _ hca (geometry_of_requires F v _ hca hreq) r hr2
    (by simp [Ctx.withVar, Ctx.lookupVar])

#verify_clean had_pair
#verify_clean channel
#verify_clean rowAt
#verify_clean source_row

end FormalRV.Audit.Gidney2025.QftStageFramed
