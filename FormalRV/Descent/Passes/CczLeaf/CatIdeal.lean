import FormalRV.QParamSpecPPM.Capsules.GenericFrameCapsule
import FormalRV.QParamSpecPPM.GateDictionary.GateDictionaryBasic
import FormalRV.QParamSpecPPM.ScopedPackets.ScopedCheckedRunIntervals
import FormalRV.QParamPPM.LadderConjugation
import FormalRV.QParamPPM.Quarter.QuarterRotEncapsulation
import FormalRV.Descent.Passes.Regroup

/-!
# The cat form's Clifford rules keep the run's product

Under `.andOpen` P4 rewrites `CX(c,t) P CX(c,t)` into the conjugated Pauli (`M-CxPCx`,
`conjugateCx`) and P5 re-selects two `CNOT`s from one control as their six quarters (`S-CXCX`,
`matchCxPair`).  Both are equalities of rotation products:

* `cnot_conj_padX`: `CNOT(c,t) · X_c · CNOT(c,t) = X_c · X_t`, beside `cnot_conj_padZ` for `Z_t`;
* `ideal_cxConj`: the window `CX(c,t) P CX(c,t)` has the ideal of the one conjugated rotation,
  for every angle of `P`;
* `ideal_cxPair`: the six quarters of `CX(c,t) CX(c,u)` have the ideal of the five P4 leaves;
* `conjugateCxF_ideal`, `conjugateCxF_good`: P4's rewrite keeps the run's ideal and its axes on the
  data; `mergedW`, the run's rotations after P4 by Toffoli form, has the ideal of the source run
  (`mergedW_ideal`) and its axes on the data (`mergedW_axes`).
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.PauliRotation
open FormalRV.QParamSpecPPM
open FormalRV.QParamSpecPPM.Junk (conjBy)
open FormalRV.QParamSpecPPM.PendingApproximation (idealRotations idealRotations_append
  idealRotations_nil)
open FormalRV.QParamSpecPPM.FrameDictionary (frameMatrix)
open FormalRV.QParamSpecPPM.GateDictionary (pauliMatrix ideal_cx)
open FormalRV.QParamSpecPPM.GenericFrameCapsule (idealRotation_data)
open FormalRV.QParamSpecPPM.SymbolicPauliExchange (DataAxis wire)
open FormalRV.QParamSpecPPM.RunCertificateProducer (rotations distinct)
open FormalRV.QParamPPM.QuarterRotEncapsulation (conjBy_mul conjBy_smul conjBy_comm_of
  c_eval_cnot_conj)
open FormalRV.QParamPPM.LadderConjugation (cnot_conj_padZ cnot_involutive)
open Matrix

/-! ## `CNOT` on the Paulis of its wires -/

/-- **`(P₀ + P₁·Y)·X·(P₀ + P₁·Y) = X·Y`** for the control's `X` and the target's `X`, in an
arbitrary ring: `X` swaps the two control projectors and `Y` commutes with all three. -/
theorem ctrl_conj_controlX {R : Type} [Ring R] (p0 p1 x y : R)
    (h00 : p0 * p0 = p0) (h11 : p1 * p1 = p1) (h01 : p0 * p1 = 0) (h10 : p1 * p0 = 0)
    (hsum : p0 + p1 = 1) (hx0 : x * p0 = p1 * x) (hx1 : x * p1 = p0 * x)
    (hy0 : y * p0 = p0 * y) (hy1 : y * p1 = p1 * y) (hyx : y * x = x * y) :
    (p0 + p1 * y) * x * (p0 + p1 * y) = x * y := by
  have e1 : p0 * x * p0 = 0 := by
    calc p0 * x * p0 = p0 * (x * p0) := by noncomm_ring
      _ = (p0 * p1) * x := by rw [hx0]; noncomm_ring
      _ = 0 := by rw [h01]; noncomm_ring
  have e2 : p0 * x * (p1 * y) = p0 * (x * y) := by
    calc p0 * x * (p1 * y) = p0 * (x * p1) * y := by noncomm_ring
      _ = (p0 * p0) * x * y := by rw [hx1]; noncomm_ring
      _ = p0 * (x * y) := by rw [h00]; noncomm_ring
  have e3 : p1 * y * x * p0 = p1 * (x * y) := by
    calc p1 * y * x * p0 = p1 * (y * x) * p0 := by noncomm_ring
      _ = p1 * x * (y * p0) := by rw [hyx]; noncomm_ring
      _ = p1 * (x * p0) * y := by rw [hy0]; noncomm_ring
      _ = (p1 * p1) * x * y := by rw [hx0]; noncomm_ring
      _ = p1 * (x * y) := by rw [h11]; noncomm_ring
  have e4 : p1 * y * x * (p1 * y) = 0 := by
    calc p1 * y * x * (p1 * y) = p1 * (y * x) * p1 * y := by noncomm_ring
      _ = p1 * x * (y * p1) * y := by rw [hyx]; noncomm_ring
      _ = p1 * (x * p1) * y * y := by rw [hy1]; noncomm_ring
      _ = (p1 * p0) * x * y * y := by rw [hx1]; noncomm_ring
      _ = 0 := by rw [h10]; noncomm_ring
  calc (p0 + p1 * y) * x * (p0 + p1 * y)
      = p0 * x * p0 + p0 * x * (p1 * y) + (p1 * y * x * p0 + p1 * y * x * (p1 * y)) := by
        noncomm_ring
    _ = (p0 + p1) * (x * y) := by rw [e1, e2, e3, e4]; noncomm_ring
    _ = x * y := by rw [hsum, one_mul]

/-- **`CNOT(c,t) · X_c · CNOT(c,t) = X_c · X_t`**: conjugating the control's `X` by a `CNOT`
multiplies in the target's `X`. -/
theorem cnot_conj_padX (dim c t : Nat) (hc : c < dim) (ht : t < dim) (hct : c ≠ t) :
    ueval_cnot dim c t * pad_u dim c σx * ueval_cnot dim c t
      = pad_u dim c σx * pad_u dim t σx := by
  have hcomm : ∀ (A B : Matrix (Fin 2) (Fin 2) ℂ),
      pad_u dim t B * pad_u dim c A = pad_u dim c A * pad_u dim t B :=
    fun A B ↦ (pad_u_disjoint_comm dim c t A B hc ht hct).symm
  show (pad_u dim c proj0 + pad_u dim c proj1 * pad_u dim t σx) * pad_u dim c σx
        * (pad_u dim c proj0 + pad_u dim c proj1 * pad_u dim t σx)
      = pad_u dim c σx * pad_u dim t σx
  exact ctrl_conj_controlX (R := Square dim) _ _ _ _
    (by rw [pad_u_mul_pad_u, proj0_mul_proj0])
    (by rw [pad_u_mul_pad_u, proj1_mul_proj1])
    (by rw [pad_u_mul_pad_u, proj0_mul_proj1, pad_u_zero])
    (by rw [pad_u_mul_pad_u, proj1_mul_proj0, pad_u_zero])
    (by rw [← pad_u_add, proj0_add_proj1_eq_id, pad_u_id hc])
    (by rw [pad_u_mul_pad_u, pad_u_mul_pad_u, σx_mul_proj0])
    (by rw [pad_u_mul_pad_u, pad_u_mul_pad_u, σx_mul_proj1])
    (hcomm _ _) (hcomm _ _) (hcomm _ _)

/-- The control's `Z` commutes with the `CNOT`. -/
theorem cnot_comm_padZc (dim c t : Nat) (hc : c < dim) (ht : t < dim) (hct : c ≠ t) :
    ueval_cnot dim c t * pad_u dim c σz = pad_u dim c σz * ueval_cnot dim c t := by
  show (pad_u dim c proj0 + pad_u dim c proj1 * pad_u dim t σx) * pad_u dim c σz
      = pad_u dim c σz * (pad_u dim c proj0 + pad_u dim c proj1 * pad_u dim t σx)
  have h0 : proj0 * σz = σz * proj0 := by rw [σz_mul_proj0, proj0_mul_σz]
  have h1 : proj1 * σz = σz * proj1 := by rw [σz_mul_proj1, proj1_mul_σz]
  rw [add_mul, mul_add, pad_u_mul_pad_u, pad_u_mul_pad_u, h0, Matrix.mul_assoc,
    ← pad_u_disjoint_comm dim c t σz σx hc ht hct, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    pad_u_mul_pad_u, pad_u_mul_pad_u, h1]

/-- The target's `X` commutes with the `CNOT`. -/
theorem cnot_comm_padXt (dim c t : Nat) (hc : c < dim) (ht : t < dim) (hct : c ≠ t) :
    ueval_cnot dim c t * pad_u dim t σx = pad_u dim t σx * ueval_cnot dim c t := by
  show (pad_u dim c proj0 + pad_u dim c proj1 * pad_u dim t σx) * pad_u dim t σx
      = pad_u dim t σx * (pad_u dim c proj0 + pad_u dim c proj1 * pad_u dim t σx)
  rw [add_mul, mul_add, pad_u_disjoint_comm dim c t proj0 σx hc ht hct, Matrix.mul_assoc,
    pad_u_mul_pad_u, ← Matrix.mul_assoc, ← pad_u_disjoint_comm dim c t proj1 σx hc ht hct,
    Matrix.mul_assoc, pad_u_mul_pad_u]

/-- Conjugating a rotation by an involution conjugates its axis. -/
theorem rotOf_conj_invol {dim : Nat} {U : Square dim} (hU : U * U = 1) (θ : ℝ) (M : Square dim) :
    U * rotOf θ M * U = rotOf θ (U * M * U) := by
  simp only [rotOf, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, hU]

/-! ## One rotation at a time -/

section Ideal

variable (dim : Nat) (env : VarEnv) (ae : ArrEnv) (off : Nat)

/-- The full-register unitary of one rotation on the data, in the source's wire order. -/
noncomputable def rotU (r : RotSym) : Square dim :=
  rotOf (r.eval env ae off).theta (frameMatrix ae dim env (.lit 0) (.lit off) r.axis)

/-- What a data axis needs for its rotation's ideal to be `rotU`. -/
structure AxisOn (P : List PFactorS) : Prop where
  quantum : ∀ f ∈ P, f.reg = .q
  distinct : (P.map (fun f ↦ off + f.qubit.eval env ae)).Nodup
  bounded : ∀ f ∈ P, off + f.qubit.eval env ae < dim

theorem AxisOn.of_data {P : List PFactorS} (h : DataAxis dim env ae off P) :
    AxisOn dim env ae off P := by
  have hw : ∀ f ∈ P, wire env ae off f = off + f.qubit.eval env ae := fun f hf ↦ by
    simp only [wire, h.quantum f hf, PReg.offset]
  refine ⟨h.quantum, ?_, fun f hf ↦ hw f hf ▸ h.bounded f hf⟩
  have := h.distinct
  rwa [List.map_congr_left hw] at this

variable {dim env ae off}

/-- **The ideal of a rotation, then the rest**: conjugation by `rotU`, then the rest's ideal. -/
theorem ideal_cons_rotU (r : RotSym) (rs : List RotSym) (h : AxisOn dim env ae off r.axis)
    (ρ : DensityMat dim) :
    idealRotations dim env ae off (r :: rs) ρ =
      idealRotations dim env ae off rs (conjBy (rotU dim env ae off r) ρ) := by
  rw [show r :: rs = [r] ++ rs from rfl, idealRotations_append,
    idealRotation_data ae dim env (.lit 0) off r h.quantum h.distinct h.bounded]
  rfl

/-- The frame matrix of one data factor is its padded Pauli. -/
theorem frameMatrix_one (f : PFactorS) (hf : f.reg = .q) :
    frameMatrix ae dim env (.lit 0) (.lit off) [f] =
      pad_u dim (off + f.qubit.eval env ae) (pauliMatrix f.kind) := by
  simp [frameMatrix, ToCirc.wireOf, hf, FormalRV.Symbolic.NExpr.eval]

/-- The frame matrix of two data factors on distinct wires is the product of their Paulis. -/
theorem frameMatrix_two (f g : PFactorS) (hf : f.reg = .q) (hg : g.reg = .q) :
    frameMatrix ae dim env (.lit 0) (.lit off) [f, g] =
      pad_u dim (off + g.qubit.eval env ae) (pauliMatrix g.kind) *
        pad_u dim (off + f.qubit.eval env ae) (pauliMatrix f.kind) := by
  simp [frameMatrix, ToCirc.wireOf, hf, hg, FormalRV.Symbolic.NExpr.eval]

/-- **[M-CxPCx] is an equality of products**: `CX(c,t) P CX(c,t)` for a rotation `P` (of any
angle) about one Pauli `Z` or `X` on `c` or `t` has the ideal of the one rotation about the
conjugated axis `conjAxis c t`. -/
theorem ideal_cxConj (c t : GExpr) (p : RotSym) (f : PFactorS) (hp : p.axis = [f])
    (hfq : f.reg = .q) (hk : f.kind = .z ∨ f.kind = .x) (hf : f.qubit = c ∨ f.qubit = t)
    (hc : off + c.eval env ae < dim) (ht : off + t.eval env ae < dim)
    (hct : c.eval env ae ≠ t.eval env ae) (ρ : DensityMat dim) :
    idealRotations dim env ae off (cxRotsSym c t ++ p :: cxRotsSym c t) ρ =
      idealRotations dim env ae off [{ p with axis := conjAxis c t f }] ρ := by
  have hct' : c ≠ t := fun e ↦ hct (by rw [e])
  have hw : off + c.eval env ae ≠ off + t.eval env ae := by omega
  have hfw : off + f.qubit.eval env ae < dim := by
    rcases hf with e | e <;> rw [e] <;> assumption
  have hP : AxisOn dim env ae off p.axis :=
    ⟨by simp [hp, hfq], by simp [hp], by simp [hp, hfw]⟩
  set CN := ueval_cnot dim (off + c.eval env ae) (off + t.eval env ae) with hCN
  have hinv : CN * CN = 1 := cnot_involutive dim _ _ hc ht hw
  have hCNh : CNᴴ = CN := MeasureResetCore.cnot_conjTranspose dim _ _ hc ht hw
  rw [idealRotations_append, ideal_cx dim env ae off c t hc ht hct, c_eval_cnot_conj,
    ideal_cons_rotU p _ hP, ideal_cx dim env ae off c t hc ht hct, c_eval_cnot_conj,
    ← conjBy_mul, ← conjBy_mul, ← hCN]
  -- the conjugated axis is on two distinct data wires or is `f` itself
  have key : CN * frameMatrix ae dim env (.lit 0) (.lit off) [f] * CN =
      frameMatrix ae dim env (.lit 0) (.lit off) (conjAxis c t f) := by
    rw [frameMatrix_one f hfq]
    rcases hk with hz | hx <;> rcases hf with hfc | hft
    · have : conjAxis c t f = [f] := by simp [conjAxis, hz, hfc, hct']
      rw [this, frameMatrix_one f hfq, hz, hfc, pauliMatrix, hCN,
        cnot_comm_padZc dim _ _ hc ht hw, Matrix.mul_assoc, hinv, Matrix.mul_one]
    · have : conjAxis c t f = [⟨c, .z, .q⟩, f] := by simp [conjAxis, hz, hft]
      rw [this, frameMatrix_two _ f rfl hfq, hz, hft, pauliMatrix, hCN,
        cnot_conj_padZ dim _ _ hc ht hw]
      exact pad_u_disjoint_comm dim _ _ σz σz hc ht hw
    · have : conjAxis c t f = [f, ⟨t, .x, .q⟩] := by simp [conjAxis, hx, hfc]
      rw [this, frameMatrix_two f _ hfq rfl, hx, hfc, pauliMatrix, hCN,
        cnot_conj_padX dim _ _ hc ht hw]
      exact pad_u_disjoint_comm dim _ _ σx σx hc ht hw
    · have : conjAxis c t f = [f] := by simp [conjAxis, hx, hft, Ne.symm hct']
      rw [this, frameMatrix_one f hfq, hx, hft, pauliMatrix, hCN,
        cnot_comm_padXt dim _ _ hc ht hw, Matrix.mul_assoc, hinv, Matrix.mul_one]
  have hP' : AxisOn dim env ae off (conjAxis c t f) := by
    rcases hk with hz | hx <;> rcases hf with hfc | hft
    · have : conjAxis c t f = [f] := by simp [conjAxis, hz, hfc, hct']
      rw [this]; exact ⟨by simp [hfq], by simp, by simp [hfw]⟩
    · have : conjAxis c t f = [⟨c, .z, .q⟩, f] := by simp [conjAxis, hz, hft]
      rw [this]
      refine ⟨by simp [hfq], ?_, by simp [hc, hfw]⟩
      simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_singleton, hft,
        List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true]
      exact hw
    · have : conjAxis c t f = [f, ⟨t, .x, .q⟩] := by simp [conjAxis, hx, hfc]
      rw [this]
      refine ⟨by simp [hfq], ?_, by simp [ht, hfw]⟩
      simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_singleton, hfc,
        List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true]
      exact hw
    · have : conjAxis c t f = [f] := by simp [conjAxis, hx, hft, Ne.symm hct']
      rw [this]; exact ⟨by simp [hfq], by simp, by simp [hfw]⟩
  rw [ideal_cons_rotU _ _ hP', idealRotations_nil]
  refine congrArg (fun M ↦ conjBy M ρ) ?_
  simp only [rotU]
  rw [rotOf_conj_invol hinv, hp, key]
  rfl

/-- The angle of a rotation at a parameter point. -/
theorem rotSym_theta (r : RotSym) :
    (r.eval env ae off).theta =
      if r.neg then -(Real.pi / 2 ^ r.exp.eval env ae) else Real.pi / 2 ^ r.exp.eval env ae := by
  simp only [RotSym.eval, FormalRV.Descent.AngleDepth.RotN.theta,
    FormalRV.Descent.AngleDepth.RAngleN.val]
  rfl

/-- **[S-CXCX] is an equality of products**: the six quarters of `CX(c,t) CX(c,u)` have the ideal
of the five rotations P4 leaves, `Q(Z_c X_t) Z_c Q(−X_t) Q(Z_c X_u) Q(−X_u)`, for either sign of
the Pauli `Z_c`. -/
theorem ideal_cxPair (c t u : GExpr) (z : RotSym) (hz : z.axis = [⟨c, .z, .q⟩])
    (hze : z.exp.eval env ae = 1) (hc : off + c.eval env ae < dim)
    (ht : off + t.eval env ae < dim) (hu : off + u.eval env ae < dim)
    (hct : c.eval env ae ≠ t.eval env ae) (hcu : c.eval env ae ≠ u.eval env ae)
    (ρ : DensityMat dim) :
    idealRotations dim env ae off (cxRotsSym c t ++ cxRotsSym c u) ρ =
      idealRotations dim env ae off
        [⟨false, .lit 2, [⟨c, .z, .q⟩, ⟨t, .x, .q⟩]⟩, z, ⟨true, .lit 2, [⟨t, .x, .q⟩]⟩,
          ⟨false, .lit 2, [⟨c, .z, .q⟩, ⟨u, .x, .q⟩]⟩, ⟨true, .lit 2, [⟨u, .x, .q⟩]⟩] ρ := by
  have hwt : off + c.eval env ae ≠ off + t.eval env ae := by omega
  have hwu : off + c.eval env ae ≠ off + u.eval env ae := by omega
  have two : ∀ v : GExpr, off + v.eval env ae < dim → c.eval env ae ≠ v.eval env ae →
      AxisOn dim env ae off [⟨c, .z, .q⟩, ⟨v, .x, .q⟩] := fun v hv hcv ↦
    ⟨by simp, by simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_singleton,
      List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true]; omega,
      by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro f (rfl | rfl) <;> assumption⟩
  have one : ∀ (v : GExpr) (k : FormalRV.PPM.Prog.PKind), off + v.eval env ae < dim →
      AxisOn dim env ae off [⟨v, k, .q⟩] := fun v k hv ↦
    ⟨by simp, by simp, by simp only [List.mem_singleton]; rintro f rfl; exact hv⟩
  have hzax : AxisOn dim env ae off z.axis := hz ▸ one c .z hc
  set Zm : RotSym := ⟨true, .lit 2, [⟨c, .z, .q⟩]⟩ with hZm
  have hs : cxRotsSym c t ++ cxRotsSym c u =
      [⟨false, .lit 2, [⟨c, .z, .q⟩, ⟨t, .x, .q⟩]⟩, Zm, ⟨true, .lit 2, [⟨t, .x, .q⟩]⟩,
        ⟨false, .lit 2, [⟨c, .z, .q⟩, ⟨u, .x, .q⟩]⟩, Zm, ⟨true, .lit 2, [⟨u, .x, .q⟩]⟩] := rfl
  rw [hs, ideal_cons_rotU _ _ (two t ht hct), ideal_cons_rotU _ _ (one c .z hc),
    ideal_cons_rotU _ _ (one t .x ht), ideal_cons_rotU _ _ (two u hu hcu),
    ideal_cons_rotU _ _ (one c .z hc), ideal_cons_rotU _ _ (one u .x hu), idealRotations_nil,
    ideal_cons_rotU _ _ (two t ht hct), ideal_cons_rotU _ _ hzax,
    ideal_cons_rotU _ _ (one t .x ht), ideal_cons_rotU _ _ (two u hu hcu),
    ideal_cons_rotU _ _ (one u .x hu), idealRotations_nil]
  refine congrArg (conjBy _) ?_
  -- `Z_c` passes `Q(Z_c X_u)` and `Q(−X_t)`, and two `Q(−Z_c)` are `Z_c` up to a sign
  have hZ : frameMatrix ae dim env (.lit 0) (.lit off) Zm.axis = pad_u dim (off + c.eval env ae) σz :=
    frameMatrix_one (f := ⟨c, .z, .q⟩) rfl
  have hZZ : pad_u dim (off + c.eval env ae) σz * pad_u dim (off + c.eval env ae) σz = 1 := by
    rw [pad_u_mul_pad_u, σz_mul_σz, pad_u_id hc]
  have cT : rotU dim env ae off Zm * rotU dim env ae off ⟨true, .lit 2, [⟨t, .x, .q⟩]⟩ =
      rotU dim env ae off ⟨true, .lit 2, [⟨t, .x, .q⟩]⟩ * rotU dim env ae off Zm := by
    simp only [rotU]
    rw [hZ, frameMatrix_one (f := ⟨t, .x, .q⟩) rfl]
    exact rotOf_comm (pad_u_disjoint_comm dim _ _ σz σx hc ht hwt) _ _
  have cB : rotU dim env ae off Zm *
        rotU dim env ae off ⟨false, .lit 2, [⟨c, .z, .q⟩, ⟨u, .x, .q⟩]⟩ =
      rotU dim env ae off ⟨false, .lit 2, [⟨c, .z, .q⟩, ⟨u, .x, .q⟩]⟩ *
        rotU dim env ae off Zm := by
    simp only [rotU]
    rw [hZ, frameMatrix_two (f := ⟨c, .z, .q⟩) (g := ⟨u, .x, .q⟩) rfl rfl]
    refine rotOf_comm ?_ _ _
    simp only [pauliMatrix]
    rw [← Matrix.mul_assoc, ← pad_u_disjoint_comm dim _ _ σz σx hc hu hwu, Matrix.mul_assoc]
  have hsq : ∃ s : ℂ, s * star s = 1 ∧
      rotU dim env ae off Zm * rotU dim env ae off Zm = s • rotU dim env ae off z := by
    simp only [rotU]
    rw [hZ, hz, frameMatrix_one (f := ⟨c, .z, .q⟩) rfl, rotOf_mul_same hZZ, rotSym_theta,
      rotSym_theta, hze]
    simp only [pauliMatrix, hZm, ite_true, FormalRV.Symbolic.NExpr.eval]
    have h4 : -(Real.pi / 2 ^ 2) + -(Real.pi / 2 ^ 2) = -(Real.pi / 2) := by ring
    rw [h4]
    cases z.neg
    · refine ⟨-1, by simp, ?_⟩
      simp only [Bool.false_eq_true, ite_false, pow_one]
      rw [rotOf_neg_pi_div_two, rotOf_pi_div_two, smul_smul]
      norm_num
    · exact ⟨1, by simp, by simp⟩
  obtain ⟨s, hs1, hs2⟩ := hsq
  rw [conjBy_comm_of cB, conjBy_comm_of cT,
    ← conjBy_mul (rotU dim env ae off Zm) (rotU dim env ae off Zm), hs2, conjBy_smul, hs1, one_smul]

/-- The ideal of a list sees its head's tail only through the tail's ideal. -/
theorem ideal_cons_congr (r : RotSym) {rs rs' : List RotSym}
    (h : ∀ ρ, idealRotations dim env ae off rs ρ = idealRotations dim env ae off rs' ρ)
    (ρ : DensityMat dim) :
    idealRotations dim env ae off (r :: rs) ρ = idealRotations dim env ae off (r :: rs') ρ := by
  rw [show r :: rs = [r] ++ rs from rfl, show r :: rs' = [r] ++ rs' from rfl,
    idealRotations_append, idealRotations_append, h]

end Ideal

/-! ## [M-CxPCx] over a run -/

section Conj

variable {B : Nat} {env : VarEnv} {ae : ArrEnv} {off : Nat}

/-- The axis `conjAxis` gives is on the data when the `CNOT`'s and the Pauli's are. -/
theorem conjAxis_data (fc ft f : PFactorS) (hc : fc.reg = .q) (ht : ft.reg = .q)
    (h1 : DataAxis B env ae off [fc, ft]) (hp : DataAxis B env ae off [f])
    (hf : f.qubit = fc.qubit ∨ f.qubit = ft.qubit) :
    DataAxis B env ae off (conjAxis fc.qubit ft.qubit f) := by
  have hfq : f.reg = .q := hp.quantum f (by simp)
  have hwc : wire env ae off fc = off + fc.qubit.eval env ae := by simp [wire, hc, PReg.offset]
  have hwt : wire env ae off ft = off + ft.qubit.eval env ae := by simp [wire, ht, PReg.offset]
  have hne : off + fc.qubit.eval env ae ≠ off + ft.qubit.eval env ae := by
    have := h1.distinct
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_singleton,
      List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true] at this
    rwa [hwc, hwt] at this
  have bc : off + fc.qubit.eval env ae < B := hwc ▸ h1.bounded fc (by simp)
  have bt : off + ft.qubit.eval env ae < B := hwt ▸ h1.bounded ft (by simp)
  unfold conjAxis
  split_ifs with h₁ h₂
  · refine ⟨by simp [hfq], ?_, ?_⟩
    · simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_singleton,
        List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true]
      simpa [wire, hfq, PReg.offset, h₁.2] using! hne
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro g (rfl | rfl)
      · simpa [wire, PReg.offset] using! bc
      · simpa [wire, hfq, PReg.offset, h₁.2] using! bt
  · refine ⟨by simp [hfq], ?_, ?_⟩
    · simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_singleton,
        List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true]
      simpa [wire, hfq, PReg.offset, h₂.2] using! hne
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro g (rfl | rfl)
      · simpa [wire, hfq, PReg.offset, h₂.2] using! bc
      · simpa [wire, PReg.offset] using! bt
  · exact hp

/-- **[M-CxPCx] keeps the run's axes on the data.** -/
theorem conjugateCxF_good (n : Nat) (rs : List RotSym)
    (h : RotMergeSoundness.GoodRun (DataAxis B env ae off) rs) :
    RotMergeSoundness.GoodRun (DataAxis B env ae off) (conjugateCxF n rs) := by
  fun_induction conjugateCxF n rs with
  | case1 rs => exact h
  | case2 n r1 r2 r3 p r4 r5 r6 rest fc ft f hp h1 hc ih =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · obtain ⟨-, -, hfc, hft, -, -, -, -, -, hf⟩ := hc
        exact conjAxis_data fc ft f hfc hft (h1 ▸ h r1 (by simp)) (hp ▸ h p (by simp)) hf
      · exact ih (fun y hy ↦ h y (by simp [hy])) x hx
  | case3 n r1 r2 r3 p r4 r5 r6 rest fc ft f _ _ _ ih =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h x (by simp)
      · exact ih (fun y hy ↦ h y (List.mem_cons_of_mem _ hy)) x hx
  | case4 n r1 r2 r3 p r4 r5 r6 rest _ ih =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h x (by simp)
      · exact ih (fun y hy ↦ h y (List.mem_cons_of_mem _ hy)) x hx
  | case5 n r rest _ ih =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h x (by simp)
      · exact ih (fun y hy ↦ h y (List.mem_cons_of_mem _ hy)) x hx
  | case6 n => exact fun x hx ↦ by simp at hx

/-- **[M-CxPCx] keeps the run's product**, at every parameter point where its axes are on the
data. -/
theorem conjugateCxF_ideal {dim : Nat} (n : Nat) (rs : List RotSym)
    (h : RotMergeSoundness.GoodRun (DataAxis dim env ae off) rs) :
    ∀ ρ : DensityMat dim,
      idealRotations dim env ae off (conjugateCxF n rs) ρ = idealRotations dim env ae off rs ρ := by
  fun_induction conjugateCxF n rs with
  | case1 rs => exact fun _ ↦ rfl
  | case2 n r1 r2 r3 p r4 r5 r6 rest fc ft f hp h1 hc ih =>
      obtain ⟨-, -, -, -, hcx, h456, -, hfq, hk, hf⟩ := hc
      have hd := h r1 (by simp)
      have e1 : r1 = ⟨false, .lit 2, [⟨fc.qubit, .z, .q⟩, ⟨ft.qubit, .x, .q⟩]⟩ := by
        have := hcx
        simp only [cxRotsSym, List.cons.injEq] at this
        exact this.1
      rw [e1] at hd
      have hne := hd.distinct
      simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_singleton,
        List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true, wire, PReg.offset] at hne
      have hc' := hd.bounded ⟨fc.qubit, .z, .q⟩ (by simp)
      have ht' := hd.bounded ⟨ft.qubit, .x, .q⟩ (by simp)
      simp only [wire, PReg.offset] at hc' ht'
      have hs : r1 :: r2 :: r3 :: p :: r4 :: r5 :: r6 :: rest =
          (cxRotsSym fc.qubit ft.qubit ++ p :: cxRotsSym fc.qubit ft.qubit) ++ rest := by
        rw [show r1 :: r2 :: r3 :: p :: r4 :: r5 :: r6 :: rest =
          ([r1, r2, r3] ++ p :: [r4, r5, r6]) ++ rest from rfl, h456, hcx]
      intro ρ
      rw [show { p with axis := conjAxis fc.qubit ft.qubit f } :: conjugateCxF n rest =
          [{ p with axis := conjAxis fc.qubit ft.qubit f }] ++ conjugateCxF n rest from rfl,
        idealRotations_append, ih (fun y hy ↦ h y (by simp [hy])), hs, idealRotations_append,
        ideal_cxConj fc.qubit ft.qubit p f hp hfq hk hf hc' ht' (by omega)]
  | case3 n r1 r2 r3 p r4 r5 r6 rest fc ft f _ _ _ ih =>
      exact ideal_cons_congr r1 (ih (fun y hy ↦ h y (List.mem_cons_of_mem _ hy)))
  | case4 n r1 r2 r3 p r4 r5 r6 rest _ ih =>
      exact ideal_cons_congr r1 (ih (fun y hy ↦ h y (List.mem_cons_of_mem _ hy)))
  | case5 n r rest _ ih =>
      exact ideal_cons_congr r (ih (fun y hy ↦ h y (List.mem_cons_of_mem _ hy)))
  | case6 n => exact fun _ ↦ rfl

end Conj

/-! ## The run's rotations after P4, by Toffoli form -/

open FormalRV.QParamSpecPPM.ScopedCheckedRun (merged)
open FormalRV.QParamSpecPPM.RunCertificateProducer (check)

/-- **The rotations P4 leaves for a run's source** under the Toffoli form `tof`:
`mergeCliffords` of the source's rotations, after [M-CxPCx] under `.andOpen`. -/
def mergedW (tof : TofForm) (c : Circ) : List RotSym :=
  (mergeRunW tof ⟨rotations c, distinct c, c, none⟩).rots

theorem mergedW_andOpen (c : Circ) :
    mergedW .andOpen c = RotMerge.mergeCliffords (distinct c) (conjugateCx (rotations c)) := rfl

theorem mergedW_of_ne {tof : TofForm} (h : tof ≠ .andOpen) (c : Circ) :
    mergedW tof c = merged c := by
  cases tof <;> first | rfl | exact absurd rfl h

/-- **A faithful run's P4 output is `mergedW` of its source.** -/
theorem mergeRunW_faithful (tof : TofForm) {r : Run} (h : r.Faithful) :
    (mergeRunW tof r).rots = mergedW tof r.src ∧ (mergeRunW tof r).dist = distinct r.src ∧
      (mergeRunW tof r).src = r.src := by
  obtain ⟨h1, h2⟩ := h
  cases tof <;> simp [mergeRunW, mergedW, mergeRun, h1, h2]

/-- **P4's output keeps a checked run's axes on the data**, for every Toffoli form. -/
theorem mergedW_axes {B : Nat} {env : VarEnv} {ae : ArrEnv} {off : Nat} (tof : TofForm) (c : Circ)
    (hc : check B env ae off c = true) :
    RotMergeSoundness.GoodRun (DataAxis B env ae off) (mergedW tof c) := by
  by_cases ht : tof = .andOpen
  · subst ht
    have hg := CheckedRunCompilation.admitted_axes (RunCertificateProducer.checked B env ae off c hc)
    have h0 := conjugateCxF_good (rotations c).length (rotations c) hg
    have h2 := RotMergeSoundness.mergeRotsAux_good (distinct c) (DataAxis B env ae off)
      2 (conjugateCx (rotations c)).length (conjugateCx (rotations c)) h0
    exact RotMergeSoundness.mergeRotsAux_good (distinct c) (DataAxis B env ae off) 1 _ _ h2
  · rw [mergedW_of_ne ht]
    exact ScopedCheckedRunIntervals.merged_axes B env ae off c hc

/-- **P4's output has the product of a checked run's source rotations**, for every Toffoli form. -/
theorem mergedW_ideal {dim : Nat} {env : VarEnv} {ae : ArrEnv} {off : Nat} (tof : TofForm)
    (c : Circ) (hc : check dim env ae off c = true) (ρ : DensityMat dim) :
    idealRotations dim env ae off (mergedW tof c) ρ =
      idealRotations dim env ae off (rotations c) ρ := by
  obtain ⟨hgood, hcomm⟩ := CheckedRunCompilation.merge_inputs dim env ae off c hc
  by_cases ht : tof = .andOpen
  · subst ht
    rw [mergedW_andOpen, FlushCertificate.ideal_merge dim env ae off (conjugateCx (rotations c))
      (distinct c) _ (conjugateCxF_good _ _ hgood) hcomm ρ]
    exact conjugateCxF_ideal _ _ hgood ρ
  · rw [mergedW_of_ne ht]
    exact FlushCertificate.ideal_merge dim env ae off _ _ _ hgood hcomm ρ

#verify_clean cnot_conj_padX
#verify_clean ideal_cxConj
#verify_clean ideal_cxPair
#verify_clean conjugateCxF_ideal
#verify_clean mergedW_axes
#verify_clean mergedW_ideal

end FormalRV.Descent.Passes
