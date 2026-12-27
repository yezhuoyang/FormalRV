import FormalRV.QParamPPM.Quarter.GenericQuarterProduction

/-!
# The quarter gadget with its `|Y+⟩` ancilla coupled in `X`

`quarterXCommand` is the production quarter gadget (`quarterCommand`) with the ancilla's two
Paulis exchanged: it measures `P·X_A`, then `Z_A`, with the same `|Y+⟩` preparation and the same
two record-conditioned frames (OCaml `Ppmc.quarter_rot_x`, rule `S-HX`).  Conjugated by `H_A` its
measurements are the quarter gadget's on `H|Y+⟩`, which is `X|Y+⟩` up to a phase
(`hMatrix_mul_prepY`); the `X_A` flips the first outcome, whose frame then gives the rotation the
opposite sign.  So the gadget is the rotation `rotOf (−π/4) P` and junk on its resource wires
(`quarterXReduced_eq_junk`, `quarterXCommand_channel`): the quarter gadget's junk `qrJunk`, then
`X` and `H` on the ancilla (`qxJunk`).
-/

set_option autoImplicit false

namespace FormalRV.QParamPPM.GenericQuarterProduction

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.PPM.Prog
open FormalRV.PauliRotation
open FormalRV.QParamPPM.MeasureResetCore FormalRV.QParamPPM.LadderConjugation
open FormalRV.QParamPPM.QuarterRotEncapsulation
open FormalRV.QParamPPM.PauliBasisConjugation FormalRV.QParamPPM.PauliBasisPin
open FormalRV.QParamPPM.PauliMeasurementChannel FormalRV.QParamPPM.PauliProductResources
open FormalRV.QParamPPM.GenericQuarterChannel FormalRV.QParamSpecPPM.Junk
open Matrix

/-- **The `X`-coupled quarter gadget**: reset and `|Y+⟩` on `A`, measure `P·X_A` into `r0` and
`Z_A` into `r1`, then the frame `F` under each record. -/
noncomputable def quarterXCommand (dim A M rr r0 r1 : Nat) (P : PauliProduct)
    (F : BaseCom dim) : BaseCom dim :=
  Com.useq (Com.useq (mzIntoComC dim A rr) (prepYComC dim A))
    (Com.useq (measurementCom dim M r0 (P ++ [⟨A, .x⟩]))
      (Com.useq (measurementCom dim M r1 [⟨A, .z⟩])
        (Com.useq (Com.meas r0 F Com.cskip) (Com.meas r1 F Com.cskip))))

/-- The joint projector `(1 ± X_A·C)/2`. -/
noncomputable def jointProjX {dim : Nat} (C : Square dim) (A : Nat) (b : Bool) : Square dim :=
  halfProj dim (signOf b) (pad_u dim A σx * C)

/-- The ancilla's `Z` projector `(1 ± Z_A)/2`. -/
noncomputable def projZ (dim A : Nat) (b : Bool) : Square dim :=
  halfProj dim (signOf b) (pad_u dim A σz)

/-- The gadget's channel before its branches are collapsed. -/
noncomputable def quarterXReduced {dim : Nat} (C : Square dim) (A rr r0 r1 : Nat)
    (ρ : DensityMat dim) : DensityMat dim :=
  corrected C r1 (corrected C r0 (recorded r1 (projZ dim A)
    (recorded r0 (jointProjX C A)
      (c_eval (prepYComC dim A) (c_eval (mzIntoComC dim A rr) ρ)))))

theorem quarterXCommand_reduced (dim A M rr r0 r1 : Nat) (P : PauliProduct)
    (hr : Resources dim A M rr r0 r1)
    (hd : (P.map PFactor.qubit).Nodup) (hv : ∀ f ∈ P, f.qubit < dim)
    (hA : A ∉ P.map PFactor.qubit) (hM : M ∉ P.map PFactor.qubit)
    (h0 : r0 ∉ P.map PFactor.qubit)
    (F : BaseCom dim) (hF : ∀ ρ, c_eval F ρ = conjBy (paulis dim P) ρ)
    (ρ : DensityMat dim) (hρM : SuppAt dim M false ρ) :
    c_eval (quarterXCommand dim A M rr r0 r1 P F) ρ =
      quarterXReduced (paulis dim P) A rr r0 r1 ρ := by
  let τ := c_eval (prepYComC dim A) (c_eval (mzIntoComC dim A rr) ρ)
  have hτ : SuppAt dim M false τ :=
    suppAt_c_eval_of_fresh hr.m_lt _ (prepY_fresh (Ne.symm hr.am))
      (suppAt_c_eval_of_fresh hr.m_lt _ (mzInto_fresh (Ne.symm hr.am) hr.mrr) hρM)
  have hJd : ((P ++ [(⟨A, .x⟩ : PFactor)]).map PFactor.qubit).Nodup := by
    simpa only [List.map_append, List.map_cons, List.map_nil] using! hd.append
      (List.nodup_singleton A) (by simpa using! hA)
  have hJv : ∀ f ∈ P ++ [⟨A, PKind.x⟩], f.qubit < dim := by
    intro f hf
    rcases List.mem_append.mp hf with hf | hf
    · exact hv f hf
    · obtain rfl := List.mem_singleton.mp hf
      exact hr.a_lt
  have hJM : M ∉ (P ++ [(⟨A, PKind.x⟩ : PFactor)]).map PFactor.qubit := by
    simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append,
      List.mem_singleton, not_or]
    exact ⟨hM, Ne.symm hr.am⟩
  have hJ0 : r0 ∉ (P ++ [(⟨A, PKind.x⟩ : PFactor)]).map PFactor.qubit := by
    simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append,
      List.mem_singleton, not_or]
    exact ⟨h0, Ne.symm hr.ar0⟩
  have hafterM : SuppAt dim M false
      (c_eval (measurementCom dim M r0 (P ++ [⟨A, .x⟩])) τ) :=
    measurement_preserves_resource dim M r0 M _ hr.m_lt hJd hJv hJM hJ0
      (Ne.symm hr.mr0) hJM (Ne.symm hr.mr0) τ hτ false hτ
  have hj := measurement_channel_clean dim M r0 (P ++ [⟨A, .x⟩]) hr.m_lt
    hJd hJv hJM hJ0 (Ne.symm hr.mr0) τ hτ
  have hZd : (([⟨A, .z⟩] : PauliProduct).map PFactor.qubit).Nodup := by simp
  have hZv : ∀ f ∈ ([⟨A, .z⟩] : PauliProduct), f.qubit < dim := by
    intro f hf
    obtain rfl := List.mem_singleton.mp hf
    exact hr.a_lt
  have hZM : M ∉ ([⟨A, .z⟩] : PauliProduct).map PFactor.qubit := by
    simpa only [List.map_cons, List.map_nil, List.mem_singleton] using! Ne.symm hr.am
  have hZr : r1 ∉ ([⟨A, .z⟩] : PauliProduct).map PFactor.qubit := by
    simpa only [List.map_cons, List.map_nil, List.mem_singleton] using! Ne.symm hr.ar1
  have hz : ∀ σ : DensityMat dim, SuppAt dim M false σ →
      c_eval (measurementCom dim M r1 [⟨A, .z⟩]) σ =
        conjBy (pad_u dim r1 σx) (conjBy (halfProj dim (signOf true)
          (paulis dim [⟨A, .z⟩])) σ) +
        conjBy (halfProj dim (signOf false) (paulis dim [⟨A, .z⟩])) σ := by
    intro σ hσ
    exact measurement_channel_clean dim M r1 [⟨A, .z⟩] hr.m_lt hZd hZv hZM hZr
      (Ne.symm hr.mr1) σ hσ
  have hpx : paulis dim (P ++ [⟨A, .x⟩]) = pad_u dim A σx * paulis dim P := by
    simp [paulis_append, paulis_cons, FormalRV.QParamSpecPPM.GateDictionary.pauliMatrix]
  have hpz : paulis dim [⟨A, .z⟩] = pad_u dim A σz := by
    simp [paulis_cons, FormalRV.QParamSpecPPM.GateDictionary.pauliMatrix]
  simp only [quarterXCommand, c_eval_useq, frame_condition dim r0 P F hF,
    frame_condition dim r1 P F hF]
  rw [hz _ hafterM, hj]
  simp only [hpx, hpz, quarterXReduced, recorded, jointProjX, projZ, τ]

/-! ## Moving a conjugation through the branches -/

/-- A conjugation that commutes with the correction and with the record's projectors passes a
corrected record. -/
theorem conjBy_corrected {dim : Nat} {U D : Square dim} {r : Nat} (hUD : U * D = D * U)
    (hU : CommutesAt U r) (τ : DensityMat dim) :
    conjBy U (corrected D r τ) = corrected D r (conjBy U τ) := by
  simp only [corrected, conjBy_add]
  rw [conjBy_comm_of hUD, conjBy_comm_of (hU.proj true), conjBy_comm_of (hU.proj false)]

/-- An involution that commutes with the record's flip passes the recorded branches, conjugating
their projectors. -/
theorem conjBy_recorded {dim : Nat} {U : Square dim} {r : Nat} (hUU : U * U = 1)
    (hU : U * pad_u dim r σx = pad_u dim r σx * U) (P : Bool → Square dim)
    (τ : DensityMat dim) :
    conjBy U (recorded r P τ) = recorded r (fun b ↦ U * P b * U) (conjBy U τ) := by
  have h : ∀ b, conjBy U (conjBy (P b) τ) = conjBy (U * P b * U) (conjBy U τ) := fun b ↦ by
    rw [← conjBy_mul, ← conjBy_mul, Matrix.mul_assoc (U * P b) U U, hUU, Matrix.mul_one]
  simp only [recorded, conjBy_add]
  rw [conjBy_comm_of hU, h, h]

/-- A record flipped before its correction: the correction is the other branch's, i.e. the flip
after the correction and one more frame. -/
theorem corrected_flip {dim : Nat} {C : Square dim} {r : Nat} (hr : r < dim) (hC : C * C = 1)
    (hCr : CommutesAt C r) (τ : DensityMat dim) :
    corrected C r (conjBy (pad_u dim r σx) τ) =
      conjBy (pad_u dim r σx) (conjBy C (corrected C r τ)) := by
  have hX : pad_u dim r σx * pad_u dim r σx = 1 := by
    rw [pad_u_mul_pad_u, σx_mul_σx, pad_u_id hr]
  have p1 : BaseUCom.proj r dim true * pad_u dim r σx =
      pad_u dim r σx * BaseUCom.proj r dim false := by
    rw [proj_true_eq_pad, proj_false_eq_pad, pad_u_mul_pad_u, pad_u_mul_pad_u, σx_mul_proj0]
  have p0 : BaseUCom.proj r dim false * pad_u dim r σx =
      pad_u dim r σx * BaseUCom.proj r dim true := by
    rw [proj_true_eq_pad, proj_false_eq_pad, pad_u_mul_pad_u, pad_u_mul_pad_u, σx_mul_proj1]
  have hCX : C * pad_u dim r σx = pad_u dim r σx * C := hCr σx
  have e1 : conjBy C (conjBy (BaseUCom.proj r dim true) (conjBy (pad_u dim r σx) τ)) =
      conjBy (pad_u dim r σx) (conjBy C (conjBy (BaseUCom.proj r dim false) τ)) := by
    rw [← conjBy_mul, ← conjBy_mul, ← conjBy_mul, ← conjBy_mul]
    refine congrArg (fun M ↦ conjBy M τ) ?_
    rw [Matrix.mul_assoc, p1, ← Matrix.mul_assoc, hCX]
  have e2 : conjBy (BaseUCom.proj r dim false) (conjBy (pad_u dim r σx) τ) =
      conjBy (pad_u dim r σx) (conjBy C (conjBy C (conjBy (BaseUCom.proj r dim true) τ))) := by
    rw [← conjBy_mul, ← conjBy_mul, ← conjBy_mul, ← conjBy_mul]
    refine congrArg (fun M ↦ conjBy M τ) ?_
    rw [p0, Matrix.mul_assoc (pad_u dim r σx) C C, hC, Matrix.mul_one]
  simp only [corrected, conjBy_add]
  rw [e1, e2, add_comm]

/-- The flip of a record that is mixed afterwards is invisible. -/
theorem conjBy_padX_qrJunk {dim A rr r0 r1 : Nat} (hr0 : r0 < dim) (σ : DensityMat dim) :
    conjBy (pad_u dim r0 σx) (qrJunk dim A rr r0 r1 σ) = qrJunk dim A rr r0 r1 σ := by
  have hX : pad_u dim r0 σx * pad_u dim r0 σx = 1 := by
    rw [pad_u_mul_pad_u, σx_mul_σx, pad_u_id hr0]
  simp only [qrJunk, Function.comp_apply, mixOn_conjBy, conjBy_smul_arg, conjBy_add]
  rw [← conjBy_mul, hX, conjBy_one, add_comm]

/-- **`H|Y+⟩` is `X|Y+⟩` up to the phase `(1 − i)/√2`.** -/
theorem hMatrix_mul_prepY :
    hMatrix * prepY = ((1 - Complex.I) * ((Real.sqrt 2 : ℂ) / 2)) • (σx * prepY) := by
  ext i j
  fin_cases i <;> fin_cases j
  all_goals simp [hMatrix, prepY, sMatrix, proj0, σx, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals ring_nf
  all_goals simp only [Complex.I_sq]
  all_goals ring_nf

theorem phase_unit_sqrt :
    ((1 - Complex.I) * ((Real.sqrt 2 : ℂ) / 2)) * star ((1 - Complex.I) * ((Real.sqrt 2 : ℂ) / 2))
      = 1 := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  simp only [star_mul', star_sub, star_one, Complex.star_def, Complex.conj_I, star_div₀,
    Complex.conj_ofReal, map_ofNat]
  ring_nf
  rw [Complex.I_sq]
  linear_combination (1 / 2 : ℂ) * h2

/-! ## The channel -/

/-- **The junk of the `X`-coupled gadget**: the quarter gadget's junk, then `X` and `H` on its
ancilla. -/
noncomputable def qxJunk (dim A rr r0 r1 : Nat) (σ : DensityMat dim) : DensityMat dim :=
  conjBy (pad_u dim A hMatrix) (conjBy (pad_u dim A σx) (qrJunk dim A rr r0 r1 σ))

/-- **The `X`-coupled gadget's channel is the negative quarter rotation, then `qxJunk`.** -/
theorem quarterXReduced_eq_junk {dim A rr r0 r1 : Nat}
    (hA : A < dim) (hrr : rr < dim) (hr0 : r0 < dim) (hr1 : r1 < dim)
    (hAr : A ≠ rr) (hA0 : A ≠ r0) (hA1 : A ≠ r1)
    (hr0' : rr ≠ r0) (hr1' : rr ≠ r1) (hr01 : r0 ≠ r1)
    (C : Square dim) (hC : C * C = 1)
    (hCA : CommutesAt C A) (hCr : CommutesAt C rr)
    (hC0 : CommutesAt C r0) (hC1 : CommutesAt C r1)
    (ρ : DensityMat dim) (hr : SuppAt dim rr false ρ)
    (h0 : SuppAt dim r0 false ρ) (h1 : SuppAt dim r1 false ρ) :
    quarterXReduced C A rr r0 r1 ρ =
      qxJunk dim A rr r0 r1 (conjBy (rotOf (-(Real.pi / 4)) C) ρ) := by
  set H := pad_u dim A hMatrix with hH
  set X := pad_u dim A σx with hXd
  set Z := pad_u dim A σz with hZd
  have hHH : H * H = 1 := by rw [hH, pad_u_mul_pad_u, hMatrix_mul_hMatrix, pad_u_id hA]
  have hXX : X * X = 1 := by rw [hXd, pad_u_mul_pad_u, σx_mul_σx, pad_u_id hA]
  have hRR : pad_u dim r0 σx * pad_u dim r0 σx = 1 := by rw [pad_u_mul_pad_u, σx_mul_σx, pad_u_id hr0]
  have hHC : H * C = C * H := (hCA hMatrix).symm
  have hXC : X * C = C * X := (hCA σx).symm
  have hR0C : pad_u dim r0 σx * C = C * pad_u dim r0 σx := (hC0 σx).symm
  have hHZH : H * Z * H = X := by
    rw [hH, hZd, hXd, pad_u_mul_pad_u, pad_u_mul_pad_u, hMatrix_σz_hMatrix]
  have hHXH : H * X * H = Z := by
    rw [hH, hZd, hXd, pad_u_mul_pad_u, pad_u_mul_pad_u, hMatrix_σx_hMatrix]
  have hXZX : X * Z * X = -Z := by
    rw [hXd, hZd, pad_u_mul_pad_u, pad_u_mul_pad_u, ← pad_u_neg]
    refine congrArg (pad_u dim A) ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [σx, σz, Matrix.mul_apply, Fin.sum_univ_two]
  have hpad : ∀ (U : Matrix (Fin 2) (Fin 2) ℂ) {w : Nat}, w ≠ A →
      pad_u dim A U * pad_u dim w σx = pad_u dim w σx * pad_u dim A U :=
    fun U w hw ↦ pad_u_disjoint_comm' dim A w U σx (Ne.symm hw)
  have hcomA : ∀ (U : Matrix (Fin 2) (Fin 2) ℂ) {w : Nat}, w ≠ A →
      CommutesAt (pad_u dim A U) w := fun U w hw V ↦ pad_u_disjoint_comm' dim A w U V (Ne.symm hw)
  -- the projectors under `H` and `X`
  have hHproj : ∀ (s : ℂ) (N : Square dim), H * halfProj dim s N * H = halfProj dim s (H * N * H) :=
    fun s N ↦ by
      simp only [halfProj, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_one, hHH]
  have hXproj : ∀ (s : ℂ) (N : Square dim), X * halfProj dim s N * X = halfProj dim s (X * N * X) :=
    fun s N ↦ by
      simp only [halfProj, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_one, hXX]
  have eZ : ∀ b, H * projZ dim A b * H = projX dim A b := fun b ↦ by
    rw [projZ, hHproj, ← hZd, hHZH]; rfl
  have eJ : ∀ b, H * jointProjX C A b * H = jointProj C A b := fun b ↦ by
    rw [jointProjX, hHproj, ← hXd]
    have : H * (X * C) * H = Z * C := by
      rw [← hHXH]
      simp only [Matrix.mul_assoc]
      rw [← hHC]
    rw [this]; rfl
  have eJX : ∀ b, X * jointProj C A b * X = jointProj C A (!b) := fun b ↦ by
    rw [jointProj, hXproj, ← hZd]
    have : X * (Z * C) * X = -(Z * C) := by
      rw [show -(Z * C) = X * Z * X * C by rw [hXZX, Matrix.neg_mul]]
      simp only [Matrix.mul_assoc]
      rw [← hXC]
    rw [this]
    cases b
    · simp [jointProj, halfProj, signOf, neg_smul, smul_neg, hZd]
    · simp only [jointProj, halfProj, signOf, Bool.not_true, Bool.false_eq_true, ite_false,
        ite_true, hZd, neg_smul, one_smul, smul_neg]
      exact congrArg _ (congrArg _ (neg_neg _))
  have eXX : ∀ b, X * projX dim A b * X = projX dim A b := fun b ↦ by
    rw [projX, hXproj, ← hXd, Matrix.mul_assoc, hXX, Matrix.mul_one]
  -- the preparation under `H`
  have hτ0 := mzInto_lands_clean dim A rr hA hrr hAr ρ hr
  set τ0 := c_eval (mzIntoComC dim A rr) ρ with hτ0d
  have hprep : conjBy H (c_eval (prepYComC dim A) τ0) =
      conjBy X (c_eval (prepYComC dim A) τ0) := by
    rw [prepY_channel dim A τ0 hτ0, ← conjBy_mul, ← conjBy_mul, hH, hXd, pad_u_mul_pad_u,
      pad_u_mul_pad_u, hMatrix_mul_prepY, pad_u_smul, conjBy_smul, phase_unit_sqrt, one_smul]
  set τ := c_eval (prepYComC dim A) τ0 with hτd
  -- push `H` in, turn the `X`-coupling into the quarter gadget's on `X τ X`
  have step1 : conjBy H (quarterXReduced C A rr r0 r1 ρ) =
      corrected C r1 (corrected C r0 (recorded r1 (projX dim A)
        (recorded r0 (jointProj C A) (conjBy X τ)))) := by
    simp only [quarterXReduced]
    rw [conjBy_corrected hHC (hcomA hMatrix (Ne.symm hA1)),
      conjBy_corrected hHC (hcomA hMatrix (Ne.symm hA0)),
      conjBy_recorded hHH (hpad hMatrix (Ne.symm hA1)),
      conjBy_recorded hHH (hpad hMatrix (Ne.symm hA0)), ← hτ0d, ← hτd, hprep]
    simp only [eZ, eJ]
  -- pull `X` and the flip of `r0` out
  have hXR0 : X * pad_u dim r0 σx = pad_u dim r0 σx * X := hpad σx (Ne.symm hA0)
  have hJb : ∀ b, conjBy (jointProj C A b) (conjBy X τ) =
      conjBy X (conjBy (jointProj C A (!b)) τ) := fun b ↦ by
    rw [← eJX b, ← conjBy_mul, ← conjBy_mul]
    refine congrArg (fun M ↦ conjBy M τ) ?_
    simp only [← Matrix.mul_assoc, hXX, Matrix.one_mul]
  have step2 : recorded r0 (jointProj C A) (conjBy X τ) =
      conjBy X (conjBy (pad_u dim r0 σx) (recorded r0 (jointProj C A) τ)) := by
    simp only [recorded, conjBy_add]
    rw [hJb, hJb, Bool.not_true, Bool.not_false, conjBy_comm_of hXR0.symm,
      ← conjBy_mul (pad_u dim r0 σx) (pad_u dim r0 σx), hRR, conjBy_one, add_comm]
  have hRX1 : pad_u dim r0 σx * pad_u dim r1 σx = pad_u dim r1 σx * pad_u dim r0 σx :=
    pad_u_disjoint_comm' dim r0 r1 σx σx hr01
  have step3 : recorded r1 (projX dim A)
        (conjBy X (conjBy (pad_u dim r0 σx) (recorded r0 (jointProj C A) τ))) =
      conjBy X (conjBy (pad_u dim r0 σx)
        (recorded r1 (projX dim A) (recorded r0 (jointProj C A) τ))) := by
    have hX1 := conjBy_recorded hXX (hpad σx (Ne.symm hA1)) (projX dim A)
      (conjBy (pad_u dim r0 σx) (recorded r0 (jointProj C A) τ))
    have hR1 := conjBy_recorded hRR hRX1 (projX dim A) (recorded r0 (jointProj C A) τ)
    have hRp : ∀ b, pad_u dim r0 σx * projX dim A b * pad_u dim r0 σx = projX dim A b :=
      fun b ↦ by
        have hc : pad_u dim r0 σx * projX dim A b = projX dim A b * pad_u dim r0 σx := by
          simp only [projX, halfProj, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add,
            Matrix.add_mul, Matrix.mul_one, Matrix.one_mul]
          rw [hpad σx (Ne.symm hA0)]
        rw [hc, Matrix.mul_assoc, hRR, Matrix.mul_one]
    simp only [eXX] at hX1
    simp only [hRp] at hR1
    rw [← hX1, ← hR1]
  have hR0r1 : CommutesAt (pad_u dim r0 σx) r1 := fun V ↦ pad_u_disjoint_comm' dim r0 r1 σx V hr01
  have step4 : corrected C r1 (corrected C r0
        (conjBy X (conjBy (pad_u dim r0 σx)
          (recorded r1 (projX dim A) (recorded r0 (jointProj C A) τ))))) =
      conjBy X (conjBy (pad_u dim r0 σx) (conjBy C (quarterReduced C A rr r0 r1 ρ))) := by
    rw [← conjBy_corrected hXC (hcomA σx (Ne.symm hA0)),
      corrected_flip hr0 hC hC0, ← conjBy_corrected hXC (hcomA σx (Ne.symm hA1)),
      ← conjBy_corrected hR0C hR0r1, ← conjBy_corrected (rfl : C * C = C * C) hC1]
    rfl
  have hfinal : conjBy H (quarterXReduced C A rr r0 r1 ρ) =
      conjBy X (qrJunk dim A rr r0 r1 (conjBy (rotOf (-(Real.pi / 4)) C) ρ)) := by
    rw [step1, step2, step3, step4, quarterReduced_eq_junk hA hrr hr0 hr1 hAr hA0 hA1 hr0' hr1'
      hr01 C hC hCA hCr hC0 hC1 ρ hr h0 h1,
      show conjBy C (qrJunk dim A rr r0 r1 (conjBy (rotOf (Real.pi / 4) C) ρ)) =
        qrJunk dim A rr r0 r1 (conjBy C (conjBy (rotOf (Real.pi / 4) C) ρ)) from
        qrJunk_resourceLocal C hCA hCr hC0 hC1 _,
      frame_quarter_inverse C hC, conjBy_padX_qrJunk hr0]
  have := congrArg (conjBy H) hfinal
  rwa [← conjBy_mul, hHH, conjBy_one] at this

/-- `qxJunk` commutes with every operator that commutes with the gadget's resource wires. -/
theorem qxJunk_resourceLocal {dim A rr r0 r1 : Nat} (U : Square dim)
    (hUA : CommutesAt U A) (hUr : CommutesAt U rr)
    (hU0 : CommutesAt U r0) (hU1 : CommutesAt U r1) (σ : DensityMat dim) :
    conjBy U (qxJunk dim A rr r0 r1 σ) = qxJunk dim A rr r0 r1 (conjBy U σ) := by
  have hq : conjBy U (qrJunk dim A rr r0 r1 σ) = qrJunk dim A rr r0 r1 (conjBy U σ) :=
    qrJunk_resourceLocal U hUA hUr hU0 hU1 σ
  simp only [qxJunk]
  rw [conjBy_comm_of (hUA hMatrix), conjBy_comm_of (hUA σx), hq]

/-- **The `X`-coupled gadget's command** is the negative quarter rotation, then `qxJunk`, on
inputs clean on the parity wire and the three records. -/
theorem quarterXCommand_channel (dim A M rr r0 r1 : Nat) (P : PauliProduct)
    (hr : Resources dim A M rr r0 r1)
    (hd : (P.map PFactor.qubit).Nodup) (hv : ∀ f ∈ P, f.qubit < dim)
    (hA : A ∉ P.map PFactor.qubit) (hM : M ∉ P.map PFactor.qubit)
    (hrr : rr ∉ P.map PFactor.qubit) (h0 : r0 ∉ P.map PFactor.qubit)
    (h1 : r1 ∉ P.map PFactor.qubit)
    (F : BaseCom dim) (hF : ∀ ρ, c_eval F ρ = conjBy (paulis dim P) ρ)
    (ρ : DensityMat dim) (hρ : CleanOn dim [M, rr, r0, r1] ρ) :
    c_eval (quarterXCommand dim A M rr r0 r1 P F) ρ =
      qxJunk dim A rr r0 r1 (conjBy (rotOf (-(Real.pi / 4)) (paulis dim P)) ρ) := by
  rw [quarterXCommand_reduced dim A M rr r0 r1 P hr hd hv hA hM h0 F hF ρ (hρ M (by simp))]
  exact quarterXReduced_eq_junk hr.a_lt hr.rr_lt hr.r0_lt hr.r1_lt
    hr.arr hr.ar0 hr.ar1 hr.rr0 hr.rr1 hr.r01 (paulis dim P) (paulis_squared dim P hd hv)
    (fun N ↦ paulis_comm_resource dim A P hA N)
    (fun N ↦ paulis_comm_resource dim rr P hrr N)
    (fun N ↦ paulis_comm_resource dim r0 P h0 N)
    (fun N ↦ paulis_comm_resource dim r1 P h1 N)
    ρ (hρ rr (by simp)) (hρ r0 (by simp)) (hρ r1 (by simp))

/-- **With the frame after it** the `X`-coupled gadget is the positive quarter rotation, then
`qxJunk`. -/
theorem quarterXCommand_frame_channel (dim A M rr r0 r1 : Nat) (P : PauliProduct)
    (hr : Resources dim A M rr r0 r1)
    (hd : (P.map PFactor.qubit).Nodup) (hv : ∀ f ∈ P, f.qubit < dim)
    (hA : A ∉ P.map PFactor.qubit) (hM : M ∉ P.map PFactor.qubit)
    (hrr : rr ∉ P.map PFactor.qubit) (h0 : r0 ∉ P.map PFactor.qubit)
    (h1 : r1 ∉ P.map PFactor.qubit)
    (F : BaseCom dim) (hF : ∀ ρ, c_eval F ρ = conjBy (paulis dim P) ρ)
    (ρ : DensityMat dim) (hρ : CleanOn dim [M, rr, r0, r1] ρ) :
    c_eval (Com.useq (quarterXCommand dim A M rr r0 r1 P F) F) ρ =
      qxJunk dim A rr r0 r1 (conjBy (rotOf (Real.pi / 4) (paulis dim P)) ρ) := by
  have hC := paulis_squared dim P hd hv
  rw [c_eval_useq, quarterXCommand_channel dim A M rr r0 r1 P hr hd hv hA hM hrr h0 h1 F hF ρ hρ,
    hF, qxJunk_resourceLocal _ (fun N ↦ paulis_comm_resource dim A P hA N)
      (fun N ↦ paulis_comm_resource dim rr P hrr N) (fun N ↦ paulis_comm_resource dim r0 P h0 N)
      (fun N ↦ paulis_comm_resource dim r1 P h1 N)]
  refine congrArg (qxJunk dim A rr r0 r1) ?_
  have h := congrArg (conjBy (paulis dim P)) (frame_quarter_inverse (paulis dim P) hC ρ)
  rw [← conjBy_mul, hC, conjBy_one] at h
  exact h.symm

#verify_clean quarterXReduced_eq_junk
#verify_clean quarterXCommand_channel
#verify_clean quarterXCommand_frame_channel

end FormalRV.QParamPPM.GenericQuarterProduction
