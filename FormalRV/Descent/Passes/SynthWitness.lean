import FormalRV.Descent.Passes.Ground.GroundProgram
import FormalRV.Descent.Passes.Observable.ObsBasic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import FormalRV.QParamSpecPPM.GateDictionary.GateDictionaryPauli
import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# The certified synthesis hypothesis is satisfiable

`SynthCert` is a hypothesis of the synthesis endpoint.  An unsatisfiable hypothesis would make
that endpoint vacuous, so this module exhibits a policy that satisfies it: truncation
(`Synthesis.truncate`, every request realised by nothing), with `eps = 2`, the largest trace
distance between two states.

The work is about the requested rotation.  Its matrix is `rotOf θ M`, where `M` is the product
of the single-qubit Paulis on its axis wires (`GateDictionary.rotSym_axis_dictionary`).  On a
valid data axis `M` is a Hermitian involution, so the rotation is unitary (`ideal_unitary`), and
it commutes with every operation on a wire at or above `D` (`ideal_commutes`).  With
`|tr(O σ)| ≤ tr σ` for a positive `σ` (`obs_trace_le`), the truncation capsule follows.
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ScopedCalls
open FormalRV.QParamSpecPPM
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpecPPM.ContextualAllocation (Placement AllocatedAs)
open FormalRV.QParamSpecPPM.PendingApproximation (idealRotations)
open FormalRV.QParamSpecPPM.SymbolicPauliExchange (DataAxis wire)
open FormalRV.QParamSpecPPM.GateDictionary (pauliMatrix rotSym_axis_dictionary)
open FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpecPPM.RegionComposition (pool)
open FormalRV.QParamPPM.GenericQuarterChannel (CommutesAt)
open FormalRV.PauliRotation (rotOf axisMat_mul_self rotOf_cancel)
open Matrix
open scoped ComplexOrder

local notation "ACursor" => FormalRV.QParamSpecPPM.ContextualAllocation.Cursor

variable {dim : Nat}

/-! ## The requested rotation -/

theorem pauliMatrix_conjTranspose (k : FormalRV.PPM.Prog.PKind) :
    (pauliMatrix k)ᴴ = pauliMatrix k := by
  cases k with
  | x => exact σx_conjTranspose
  | y => ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMatrix, σy]
  | z => exact FormalRV.QParamPPM.QuarterRotEncapsulation.σz_conjTranspose

/-- The padded Paulis of an axis. -/
noncomputable def padProd (L : List (Nat × Matrix (Fin 2) (Fin 2) ℂ)) : Square dim :=
  (L.map (fun p ↦ pad_u dim p.1 p.2)).prod

/-- A product of padded matrices off wire `w` commutes with any operation on `w`. -/
theorem padProd_comm (w : Nat) (V : Matrix (Fin 2) (Fin 2) ℂ) :
    ∀ L : List (Nat × Matrix (Fin 2) (Fin 2) ℂ), (∀ p ∈ L, p.1 ≠ w) →
      padProd (dim := dim) L * pad_u dim w V = pad_u dim w V * padProd L
  | [], _ => by simp [padProd]
  | p :: L, h => by
      have ih := padProd_comm w V L (fun q hq ↦ h q (by simp [hq]))
      have hp := pad_u_disjoint_comm' dim p.1 w p.2 V (h p (by simp))
      show pad_u dim p.1 p.2 * padProd L * pad_u dim w V =
        pad_u dim w V * (pad_u dim p.1 p.2 * padProd L)
      rw [Matrix.mul_assoc, ih, ← Matrix.mul_assoc, hp, Matrix.mul_assoc]

/-- A product of Hermitian padded matrices on distinct wires is Hermitian. -/
theorem padProd_herm : ∀ L : List (Nat × Matrix (Fin 2) (Fin 2) ℂ), (L.map Prod.fst).Nodup →
    (∀ p ∈ L, p.2ᴴ = p.2) → (padProd (dim := dim) L)ᴴ = padProd L
  | [], _, _ => by simp [padProd]
  | p :: L, hd, hh => by
      obtain ⟨hp, hL⟩ := List.nodup_cons.mp hd
      show (pad_u dim p.1 p.2 * padProd L)ᴴ = pad_u dim p.1 p.2 * padProd L
      rw [conjTranspose_mul, padProd_herm L hL (fun q hq ↦ hh q (by simp [hq])),
        pad_u_conjTranspose, hh p (by simp)]
      exact padProd_comm p.1 p.2 L (fun q hq e ↦ hp (e ▸ List.mem_map_of_mem hq))

theorem rotOf_conjTranspose {M : Square dim} (hM : Mᴴ = M) (θ : ℝ) :
    (rotOf θ M)ᴴ = rotOf (-θ) M := by
  unfold rotOf
  rw [conjTranspose_sub, conjTranspose_smul, conjTranspose_smul, conjTranspose_one, hM,
    Real.cos_neg, Real.sin_neg]
  have hc : star (Real.cos θ : ℂ) = (Real.cos θ : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  have hs : star ((Real.sin θ : ℂ) * Complex.I) = ((-Real.sin θ : ℝ) : ℂ) * Complex.I := by
    rw [Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring
  rw [hc, hs]

theorem rotOf_unitary {M : Square dim} (hM : Mᴴ = M) (hMM : M * M = 1) (θ : ℝ) :
    (rotOf θ M)ᴴ * rotOf θ M = 1 := by
  rw [rotOf_conjTranspose hM]
  simpa using rotOf_cancel hMM (-θ)

theorem rotOf_comm {M N : Square dim} (h : M * N = N * M) (θ : ℝ) :
    rotOf θ M * N = N * rotOf θ M := by
  simp only [rotOf, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, h]

/-- The axis of a request, as padded Paulis at its wires. -/
noncomputable def axisPads (ae : ArrEnv) (off : Nat) (q : Synthesis.Request) :
    List (Nat × Matrix (Fin 2) (Fin 2) ℂ) :=
  q.axis.map (fun f ↦ (wire [] ae off f, pauliMatrix f.kind))

/-- The matrix of the requested rotation. -/
noncomputable def reqU (dim : Nat) (ae : ArrEnv) (off : Nat) (q : Synthesis.Request) : Square dim :=
  Dictionary.revPerm dim * RotN.denoteSeq dim [(reqRot q).eval [] ae off] * Dictionary.revPerm dim

theorem padProd_axisPads (ae : ArrEnv) (off : Nat) (q : Synthesis.Request) :
    padProd (dim := dim) (axisPads ae off q) =
      (q.axis.map (fun f ↦ pad_u dim (f.reg.offset off + f.qubit.eval [] ae)
        (pauliMatrix f.kind))).prod := by
  simp [padProd, axisPads, List.map_map, Function.comp_def, wire]

theorem ideal_eq_conj (ae : ArrEnv) (off : Nat) (q : Synthesis.Request) (ρ : Square dim) :
    idealRotations dim [] ae off [reqRot q] ρ = reqU dim ae off q * ρ * (reqU dim ae off q)ᴴ :=
  rfl

theorem reqU_eq {D : Nat} (hD : D ≤ dim) {ae : ArrEnv} {off : Nat} {q : Synthesis.Request}
    (h : DataAxis D [] ae off q.axis) :
    reqU dim ae off q = rotOf ((reqRot q).eval [] ae off).theta (padProd (axisPads ae off q)) := by
  have hax := rotSym_axis_dictionary dim [] ae off (reqRot q)
    (by simpa [reqRot, wire] using! h.distinct)
    (fun f hf ↦ by have := h.bounded f hf; simp only [wire] at this; omega)
  unfold reqU
  simp only [RotN.denoteSeq, Matrix.one_mul, RotN.denote]
  have hrr : Dictionary.revPerm dim * Dictionary.revPerm dim = 1 :=
    Dictionary.revPerm_mul_self dim
  have hconj : ∀ (c d : ℂ) (A : Square dim),
      Dictionary.revPerm dim * (c • 1 - d • A) * Dictionary.revPerm dim =
        c • 1 - d • (Dictionary.revPerm dim * A * Dictionary.revPerm dim) := by
    intro c d A
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.mul_one, hrr]
  show _ = rotOf _ _
  unfold rotOf
  rw [hconj, hax, padProd_axisPads]
  rfl

theorem axisPads_fst (ae : ArrEnv) (off : Nat) (q : Synthesis.Request) :
    (axisPads ae off q).map Prod.fst = q.axis.map (wire [] ae off) := by
  simp [axisPads, List.map_map, Function.comp_def]

/-- The axis of a request on a valid data axis is Hermitian. -/
theorem axis_herm {D : Nat} {ae : ArrEnv} {off : Nat} {q : Synthesis.Request}
    (h : DataAxis D [] ae off q.axis) :
    (padProd (dim := dim) (axisPads ae off q))ᴴ = padProd (axisPads ae off q) :=
  padProd_herm _ (by rw [axisPads_fst]; exact h.distinct)
    (fun p hp ↦ by
      simp only [axisPads, List.mem_map] at hp
      obtain ⟨f, _, rfl⟩ := hp
      exact pauliMatrix_conjTranspose f.kind)

/-- The axis of a request on a valid data axis is an involution. -/
theorem axis_invol {D : Nat} (hD : D ≤ dim) {ae : ArrEnv} {off : Nat} {q : Synthesis.Request}
    (h : DataAxis D [] ae off q.axis) :
    padProd (dim := dim) (axisPads ae off q) * padProd (axisPads ae off q) = 1 := by
  have hax := rotSym_axis_dictionary dim [] ae off (reqRot q)
    (by simpa [reqRot, wire] using! h.distinct)
    (fun f hf ↦ by have := h.bounded f hf; simp only [wire] at this; omega)
  have e : padProd (dim := dim) (axisPads ae off q) =
      Dictionary.revPerm dim * FormalRV.PauliRotation.axisMat dim
        ((reqRot q).eval [] ae off).axis * Dictionary.revPerm dim := by
    rw [hax, padProd_axisPads]; rfl
  rw [e, Dictionary.revPerm_conj_mul, axisMat_mul_self, Matrix.mul_one,
    Dictionary.revPerm_mul_self]

/-- **The requested rotation is unitary.** -/
theorem ideal_unitary {D : Nat} (hD : D ≤ dim) {ae : ArrEnv} {off : Nat} {q : Synthesis.Request}
    (h : DataAxis D [] ae off q.axis) : (reqU dim ae off q)ᴴ * reqU dim ae off q = 1 := by
  rw [reqU_eq hD h]
  exact rotOf_unitary (axis_herm h) (axis_invol hD h) _

/-- **The requested rotation acts on the data only.** -/
theorem ideal_commutes {D : Nat} (hD : D ≤ dim) {ae : ArrEnv} {off : Nat} {q : Synthesis.Request}
    (h : DataAxis D [] ae off q.axis) : ∀ w, D ≤ w → CommutesAt (reqU dim ae off q) w := by
  intro w hw V
  rw [reqU_eq hD h]
  refine rotOf_comm (padProd_comm w V _ (fun p hp ↦ ?_)) _
  simp only [axisPads, List.mem_map] at hp
  obtain ⟨f, hf, rfl⟩ := hp
  have := h.bounded f hf
  simp only at this ⊢
  omega

/-! ## The truncation policy is certified -/

theorem commutesAt_ct {U : Square dim} {w : Nat} (h : CommutesAt U w) : CommutesAt Uᴴ w :=
  fun V ↦ by
    have := congrArg conjTranspose (h Vᴴ)
    simpa [conjTranspose_mul, pad_u_conjTranspose] using this.symm

/-- **The truncation capsule**: nothing runs; the ideal is a unitary on the data; the error is
any bound on what data observables can see of the difference. -/
theorem trunc_capsule {D M lo : Nat} (U : Square dim) (hU : Uᴴ * U = 1)
    (hcomm : ∀ w, D ≤ w → CommutesAt U w) (hD : D ≤ lo) (hlo : lo ≤ M) (hM : M < dim)
    (ε : ℝ) (hε : 0 ≤ ε)
    (hlow : ∀ ρ : DensityMat dim, ρ.PosSemidef → ∀ O : Square dim, DObs D O →
      ‖(O * (ρ - U * ρ * Uᴴ)).trace‖ ≤ ε * ρ.trace.re) :
    OCapsule dim D M lo lo Com.cskip (fun ρ ↦ U * ρ * Uᴴ) ε where
  ordered := le_rfl
  record_after := hD
  record_before := hlo
  syndrome_lt := hM
  lowering := fun ρ _ hp O hO ↦ hlow ρ hp O hO
  ideal_clean := fun a b ha hb ρ hρ w hw ↦ by
    have hDw : D ≤ w := by
      rw [FormalRV.QParamSpecPPM.RegionComposition.mem_pool] at hw; omega
    exact FormalRV.QParamPPM.MeasureResetCore.suppAt_conj U ((hcomm w hDw).proj false) (hρ w hw)
  command_preserves := fun _ _ _ _ _ _ hV ↦ hV
  target_psd := fun _ _ hp ↦ hp
  target_trace := fun _ _ _ ↦ le_rfl
  ideal := fun O hO ↦ ⟨Uᴴ * O * U, ⟨obs_conj hO.1 U hU, fun w hw ↦
      commutesAt_mul (commutesAt_mul (commutesAt_ct (hcomm w hw)) (hO.2 w hw)) (hcomm w hw)⟩,
    fun X _ ↦ trace_mul_conj O U X⟩
  error_nonneg := hε

/-- **Truncation satisfies `SynthCert`**, with the trivial budget `2` per request.  So the
certified synthesis hypothesis is not vacuous. -/
theorem truncate_cert (genv : PPMGadgetEnv) (ae : ArrEnv) (dim D Bmax Rmax : Nat) :
    SynthCert genv ae dim D Bmax Rmax Synthesis.truncate (fun _ ↦ 2) := by
  intro q cfg hL hok
  refine ⟨.nop, rfl, fun st bb am hst ↦ ⟨[.nop], bb, am, st, ⟨1, fun F hF ↦ ?_⟩, hst, le_rfl,
    le_rfl, ⟨Com.cskip, AllocatedAs.nop cfg st ae dim []⟩, fun _ hR ↦ ?_⟩⟩
  · obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    rfl
  · have hD : D ≤ dim := by
      have := hL.data; have := hL.anc; have := hL.recs; have := hL.meas; omega
    set off := cfg.dataOff.eval [] ae
    set U := reqU dim ae off q
    have hU : Uᴴ * U = 1 := ideal_unitary hD hok.axis
    have hcomm : ∀ w, D ≤ w → CommutesAt U w := ideal_commutes hD hok.axis
    refine ⟨Com.cskip, 2, le_rfl, AllocatedAs.nop cfg st ae dim [],
      (trunc_capsule U hU hcomm (by have := hL.data; have := hL.anc; omega)
        (by have := hL.recs; omega) hL.meas 2 (by norm_num) (fun ρ hp O hO ↦ ?_)).ideal_congr
        (fun ρ ↦ ideal_eq_conj ae off q ρ)⟩
    have e : (O * (ρ - U * ρ * Uᴴ)).trace = (O * ρ).trace - ((Uᴴ * O * U) * ρ).trace := by
      rw [Matrix.mul_sub, trace_sub, trace_mul_conj]
    rw [e]
    calc _ ≤ ‖(O * ρ).trace‖ + ‖((Uᴴ * O * U) * ρ).trace‖ := norm_sub_le _ _
      _ ≤ ρ.trace.re + ρ.trace.re :=
          add_le_add (obs_trace_le hO.1 hp) (obs_trace_le (obs_conj hO.1 U hU) hp)
      _ = 2 * ρ.trace.re := by ring

/-! ## Truncation, quantitatively -/

theorem rotOf_ct {M : Square dim} (hM : Mᴴ = M) (θ : ℝ) :
    (rotOf θ M)ᴴ = (Real.cos θ : ℂ) • 1 + ((Real.sin θ : ℂ) * Complex.I) • M := by
  unfold rotOf
  rw [conjTranspose_sub, conjTranspose_smul, conjTranspose_smul, conjTranspose_one, hM]
  simp only [Complex.star_def, Complex.conj_ofReal, map_mul, Complex.conj_I]
  module

/-- The observable seen through a dropped rotation, split into four conjugated observables. -/
theorem trunc_identity {M O : Square dim} (hM : Mᴴ = M) (θ : ℝ) :
    O - (rotOf θ M)ᴴ * O * rotOf θ M =
      ((Real.sin θ ^ 2 : ℝ) : ℂ) • (O - M * O * M) -
        ((Real.cos θ * Real.sin θ : ℝ) : ℂ) •
          (rotOf (-(Real.pi / 4)) M * O * (rotOf (-(Real.pi / 4)) M)ᴴ -
            (rotOf (-(Real.pi / 4)) M)ᴴ * O * rotOf (-(Real.pi / 4)) M) := by
  have hcs : ((Real.cos θ : ℂ)) ^ 2 + ((Real.sin θ : ℂ)) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  have h4 : ((Real.cos (Real.pi / 4) : ℂ)) * ((Real.sin (Real.pi / 4) : ℂ)) = 1 / 2 := by
    have := Real.sin_two_mul (Real.pi / 4)
    rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two] at this
    have h4r : Real.cos (Real.pi / 4) * Real.sin (Real.pi / 4) = 1 / 2 := by linarith
    rw [← Complex.ofReal_mul, h4r]; norm_num
  rw [rotOf_ct hM, rotOf_ct hM]
  unfold rotOf
  simp only [Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, Complex.ofReal_pow,
    Complex.ofReal_mul]
  generalize (Real.cos θ : ℂ) = c at *
  generalize (Real.sin θ : ℂ) = s at *
  generalize (Real.cos (Real.pi / 4) : ℂ) = c4 at *
  generalize (Real.sin (Real.pi / 4) : ℂ) = s4 at *
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  match_scalars
  all_goals first
    | linear_combination (-1 : ℂ) * hcs
    | linear_combination (2 * c * s * Complex.I) * h4
    | linear_combination (-2 * c * s * Complex.I) * h4
    | linear_combination s ^ 2 * Complex.I_sq

theorem trace_conj_swap (O U ρ : Square dim) :
    (O * (U * ρ * Uᴴ)).trace = (Uᴴ * O * U * ρ).trace := by
  rw [show O * (U * ρ * Uᴴ) = O * U * ρ * Uᴴ by simp only [Matrix.mul_assoc],
    trace_mul_comm (O * U * ρ), show Uᴴ * (O * U * ρ) = Uᴴ * O * U * ρ by
      simp only [Matrix.mul_assoc]]

/-- **Dropping a rotation by `θ` costs at most `2·|sin θ|·(|sin θ| + |cos θ|)`** in the
observable sense: about `2|θ|` for a small angle, and at most `4·|sin θ|`. -/
theorem trunc_lowering {M O ρ : Square dim} (hM : Mᴴ = M) (hMM : M * M = 1) (hO : Obs O)
    (hρ : ρ.PosSemidef) (θ : ℝ) :
    ‖(O * (ρ - rotOf θ M * ρ * (rotOf θ M)ᴴ)).trace‖ ≤
      2 * |Real.sin θ| * (|Real.sin θ| + |Real.cos θ|) * ρ.trace.re := by
  set V := rotOf (-(Real.pi / 4)) M
  have hV : Vᴴ * V = 1 := rotOf_unitary hM hMM _
  have hV' : (Vᴴ)ᴴ * Vᴴ = 1 := by
    rw [conjTranspose_conjTranspose]; exact mul_eq_one_comm.mp hV
  have hMu : Mᴴ * M = 1 := by rw [hM]; exact hMM
  have oM : Obs (M * O * M) := by simpa [hM] using obs_conj hO M hMu
  have oV1 : Obs (V * O * Vᴴ) := by simpa using obs_conj hO Vᴴ hV'
  have oV2 : Obs (Vᴴ * O * V) := obs_conj hO V hV
  have key : (O * (ρ - rotOf θ M * ρ * (rotOf θ M)ᴴ)).trace =
      ((Real.sin θ ^ 2 : ℝ) : ℂ) * ((O * ρ).trace - (M * O * M * ρ).trace) -
        ((Real.cos θ * Real.sin θ : ℝ) : ℂ) *
          ((V * O * Vᴴ * ρ).trace - (Vᴴ * O * V * ρ).trace) := by
    rw [Matrix.mul_sub, trace_sub, trace_conj_swap, ← trace_sub, ← Matrix.sub_mul,
      trunc_identity hM θ]
    simp only [Matrix.sub_mul, Matrix.smul_mul, trace_sub, trace_smul, smul_eq_mul]
    rfl
  rw [key]
  have t1 := obs_trace_le hO hρ
  have t2 := obs_trace_le oM hρ
  have t3 := obs_trace_le oV1 hρ
  have t4 := obs_trace_le oV2 hρ
  have hs1 : |Real.sin θ| ≤ 1 := Real.abs_sin_le_one θ
  have hc1 : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
  have htr : 0 ≤ ρ.trace.re := re_trace_nonneg hρ
  calc _ ≤ ‖((Real.sin θ ^ 2 : ℝ) : ℂ) * ((O * ρ).trace - (M * O * M * ρ).trace)‖ +
        ‖((Real.cos θ * Real.sin θ : ℝ) : ℂ) *
          ((V * O * Vᴴ * ρ).trace - (Vᴴ * O * V * ρ).trace)‖ := norm_sub_le _ _
    _ ≤ Real.sin θ ^ 2 * (ρ.trace.re + ρ.trace.re) +
        |Real.cos θ * Real.sin θ| * (ρ.trace.re + ρ.trace.re) := by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        gcongr
        · exact (norm_sub_le _ _).trans (add_le_add t1 t2)
        · exact (norm_sub_le _ _).trans (add_le_add t3 t4)
    _ = 2 * |Real.sin θ| * (|Real.sin θ| + |Real.cos θ|) * ρ.trace.re := by
        rw [abs_mul, ← sq_abs]
        ring

/-- The angle a request asks for. -/
noncomputable def reqTheta (ae : ArrEnv) (q : Synthesis.Request) : ℝ :=
  ((reqRot q).eval [] ae 0).theta

/-- **The truncation budget**: `2·|sin θ|·(|sin θ| + |cos θ|)` for a rotation by `θ`. -/
noncomputable def truncEps (ae : ArrEnv) (q : Synthesis.Request) : ℝ :=
  2 * |Real.sin (reqTheta ae q)| * (|Real.sin (reqTheta ae q)| + |Real.cos (reqTheta ae q)|)

/-- **Truncation is a certified synthesis policy with the budget
`2·|sin θ|·(|sin θ| + |cos θ|)`.**  No assumption remains: the endpoint's `Σ eps` is that sum over
the dropped rotations. -/
theorem truncate_cert_sin (genv : PPMGadgetEnv) (ae : ArrEnv) (dim D Bmax Rmax : Nat) :
    SynthCert genv ae dim D Bmax Rmax Synthesis.truncate (truncEps ae) := by
  intro q cfg hL hok
  refine ⟨.nop, rfl, fun st bb am hst ↦ ⟨[.nop], bb, am, st, ⟨1, fun F hF ↦ ?_⟩, hst, le_rfl,
    le_rfl, ⟨Com.cskip, AllocatedAs.nop cfg st ae dim []⟩, fun _ hR ↦ ?_⟩⟩
  · obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    rfl
  · have hD : D ≤ dim := by
      have := hL.data; have := hL.anc; have := hL.recs; have := hL.meas; omega
    set off := cfg.dataOff.eval [] ae
    set U := reqU dim ae off q
    have hU : Uᴴ * U = 1 := ideal_unitary hD hok.axis
    have hcomm : ∀ w, D ≤ w → CommutesAt U w := ideal_commutes hD hok.axis
    have hUr : U = rotOf (reqTheta ae q) (padProd (axisPads ae off q)) := reqU_eq hD hok.axis
    refine ⟨Com.cskip, truncEps ae q, le_rfl, AllocatedAs.nop cfg st ae dim [],
      (trunc_capsule U hU hcomm (by have := hL.data; have := hL.anc; omega)
        (by have := hL.recs; omega) hL.meas _ (by unfold truncEps; positivity)
        (fun ρ hp O hO ↦ ?_)).ideal_congr (fun ρ ↦ ideal_eq_conj ae off q ρ)⟩
    rw [hUr]
    have := trunc_lowering (axis_herm (dim := dim) hok.axis) (axis_invol hD hok.axis) hO.1 hp
      (reqTheta ae q)
    simpa [truncEps, mul_assoc] using this

/-- The truncation budget of a depth-`k` request is at most `2x·(x + 1)`, `x = π/2^k`. -/
theorem truncEps_le_sharp (ae : ArrEnv) (q : Synthesis.Request) :
    truncEps ae q ≤
      2 * (Real.pi / 2 ^ (q.exp.eval [] ae)) * (Real.pi / 2 ^ (q.exp.eval [] ae) + 1) := by
  set x := Real.pi / 2 ^ (q.exp.eval [] ae)
  have hx : 0 ≤ x := by positivity
  have hpi : x ≤ Real.pi := div_le_self Real.pi_pos.le (one_le_pow₀ (by norm_num))
  have e : |Real.sin (reqTheta ae q)| = Real.sin x := by
    have h : reqTheta ae q = if q.neg then -x else x := rfl
    rw [h]
    split <;> simp [Real.sin_neg, abs_neg,
      abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hx hpi)]
  have hs : Real.sin x ≤ x := Real.sin_le hx
  have hs0 : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx hpi
  have hc : |Real.cos (reqTheta ae q)| ≤ 1 := Real.abs_cos_le_one _
  unfold truncEps
  rw [e]
  have h1 : Real.sin x + |Real.cos (reqTheta ae q)| ≤ x + 1 := by linarith
  have h2 : 0 ≤ Real.sin x + |Real.cos (reqTheta ae q)| := by positivity
  calc 2 * Real.sin x * (Real.sin x + |Real.cos (reqTheta ae q)|)
      ≤ 2 * x * (Real.sin x + |Real.cos (reqTheta ae q)|) := by gcongr
    _ ≤ 2 * x * (x + 1) := by gcongr

/-- The truncation budget of a depth-`k` request is at most `4π/2^k`. -/
theorem truncEps_le (ae : ArrEnv) (q : Synthesis.Request) :
    truncEps ae q ≤ 4 * (Real.pi / 2 ^ (q.exp.eval [] ae)) := by
  set x := Real.pi / 2 ^ (q.exp.eval [] ae)
  have hx : 0 ≤ x := by positivity
  have hpi : x ≤ Real.pi := div_le_self Real.pi_pos.le (one_le_pow₀ (by norm_num))
  have e : |Real.sin (reqTheta ae q)| = Real.sin x := by
    have h : reqTheta ae q = if q.neg then -x else x := rfl
    rw [h]
    split <;> simp [Real.sin_neg, abs_neg,
      abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hx hpi)]
  have hs0 : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx hpi
  have hs1 : Real.sin x ≤ 1 := Real.sin_le_one x
  have hc : |Real.cos (reqTheta ae q)| ≤ 1 := Real.abs_cos_le_one _
  unfold truncEps
  rw [e]
  nlinarith [Real.sin_le hx]

/-- **The pass chain's endpoint with truncation, and no synthesis hypothesis.**  Every
synthesis request is dropped; the artifact's channel is within `Σ 2·|sin θ|·(|sin θ| + |cos θ|)`
over the dropped rotations — at most `Σ 4π/2^k` — of the source's, in the observable
(trace-distance) sense, up to junk on fresh resources. -/
theorem ground_endpoint_truncate (gs : GadgetEnv) (genvC : PPMGadgetEnv) (ae : ArrEnv)
    (dim D Bmax Rmax ab mb ma : Nat) (env : VarEnv) (c : Circ) (T : QParamPPMAST)
    (hgs : GadgetsOK gs) (hlibC : LibCompiled gs genvC)
    (hT : compileK c = some T) (hshift : rawShiftFree c = true)
    (hD : D ≤ ab) (hA : ab + Bmax ≤ mb) (hR : mb + Rmax ≤ ma) (hM : ma < dim) (n : Nat)
    (hadm : ∀ R, dict c = some R →
      AdmitL (AdmitCall gs (SynthOK D ae) D ae n) (SynthOK D ae) D ae env 0 R) :
    Endpoint gs Synthesis.truncate (truncEps ae) genvC ae dim D Bmax Rmax ab mb ma env c T :=
  ground_endpoint_synth gs Synthesis.truncate (truncEps ae) genvC ae dim D Bmax Rmax ab mb ma env
    c T (truncate_cert_sin genvC ae dim D Bmax Rmax) hgs hlibC hT hshift
    (fun _ b h ↦ by simp only [Synthesis.truncate, Option.some.injEq] at h; subst h; rfl)
    hD hA hR hM n hadm

#verify_clean truncEps_le
#verify_clean truncEps_le_sharp
#verify_clean ground_endpoint_truncate
#verify_clean trunc_lowering
#verify_clean truncate_cert_sin
#verify_clean obs_trace_le
#verify_clean ideal_unitary
#verify_clean ideal_commutes
#verify_clean truncate_cert

end FormalRV.Descent.Passes
