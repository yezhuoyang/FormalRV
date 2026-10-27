import FormalRV.QParamSpecPPM.GateDictionary.RzDictionary
import FormalRV.QParamSpecPPM.Allocator.ContextualAllocation
import FormalRV.QParamPPM.Quarter.QuarterRotEncapsulation
import FormalRV.QParamPPM.JunkForget

/-!
# Built-in rotation capsules at the actual allocator boundary

These rules reuse the existing full-register quarter-rotation proof. The input matrix may be
entangled with arbitrary spectator wires. The target pin names the production `rotToPPM` and
stateful allocator; the final conditional frames are included in the certified command.
-/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.BuiltinRotationCapsules

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc
open FormalRV.Descent FormalRV.Descent.AngleDepth
open FormalRV.PauliRotation FormalRV.PPM.Prog
open FormalRV.QParamSpecPPM.Junk FormalRV.QParamSpecPPM.PendingApproximation
open FormalRV.QParamSpecPPM.ContextualAllocation
open FormalRV.QParamPPM.QuarterRotEncapsulation
open FormalRV.QParamSpec.QParamSpec.Meaning
open Matrix
open scoped Matrix.Norms.L2Operator

/-- One exact local identity gives a zero-error singleton certificate. No global Lipschitz
premise is needed: there is no preceding approximation error to amplify. -/
theorem exact_single {dim : Nat} {env : VarEnv} {aenv : ArrEnv} {off : Nat}
    (r : RotSym) {W : List Nat} {Cp : BaseCom dim}
    {J : DensityMat dim → DensityMat dim}
    (h : ∀ ρ, CleanOn dim W ρ → c_eval Cp ρ = J (idealRotations dim env aenv off [r] ρ)) :
    FlushCertificate.Certificate dim env aenv off [r] W Cp J 0 := by
  apply FlushCertificate.Certificate.single
  intro ρ hρ
  rw [h ρ hρ, sub_self, norm_zero, zero_mul]

/-- Depth zero is a global phase for every axis and either sign. Its removal is exact on
density matrices, even when an axis expression is empty or carries spectator factors. -/
theorem ideal_depth_zero (dim : Nat) (env : VarEnv) (aenv : ArrEnv) (off : Nat)
    (r : RotSym) (he : r.exp.eval env aenv = 0) (ρ : DensityMat dim) :
    idealRotations dim env aenv off [r] ρ = ρ := by
  unfold idealRotations
  simp only [List.map_cons, List.map_nil, RotN.denoteSeq, Matrix.one_mul]
  have hrot : FormalRV.Descent.RotN.denote dim (r.eval env aenv off) = -1 := by
    simp only [RotN.denote, RotN.theta, RotSym.eval, RAngleN.val, he, pow_zero, div_one]
    cases r.neg <;> simp
  rw [hrot]
  simp [Dictionary.revPerm_mul_self]
  exact neg_neg ρ

/-- The actual depth-zero emitter has the exact singleton certificate, for all pending sites. -/
theorem depth_zero (dim : Nat) (env : VarEnv) (aenv : ArrEnv) (off : Nat)
    (r : RotSym) (he : r.exp.eval env aenv = 0) (W : List Nat) :
    FlushCertificate.Certificate dim env aenv off [r] W Com.cskip id 0 := by
  apply exact_single
  intro ρ _
  simp [ideal_depth_zero dim env aenv off r he, c_eval]

/-- The actual closed depth-zero branch is independent of synthesis policy, inlining fuel,
and placement. It does not consume records or leave a deferred frame. -/
theorem depth_zero_realizes (policy : Synthesis.Policy) (genv : PPMGadgetEnv) (fuel : Nat)
    (cfg : Placement) (st : Cursor) (aenv : ArrEnv) (dim : Nat) (env : VarEnv)
    (site : GExpr) (r : RotSym) (hc : closedE r.exp = true) (he : r.exp.eval [] [] = 0) :
    Realizes policy genv fuel cfg st st aenv dim env (rotToPPM site r) Com.cskip := by
  rw [show rotToPPM site r = .nop by simp [rotToPPM, hc, he]]
  exact Realizes.nop policy genv fuel cfg st aenv dim env

/-- General singleton-Z dictionary, reusing the existing basis and global-phase bridge. -/
theorem ideal_z (dim : Nat) (env : VarEnv) (aenv : ArrEnv) (off : Nat)
    (q e : GExpr) (neg : Bool) (hq : off + q.eval env aenv < dim) (ρ : DensityMat dim) :
    idealRotations dim env aenv off [⟨neg, e, [⟨q, .z, .q⟩]⟩] ρ =
      c_eval (Com.embedU (BaseUCom.Rz
        (2 * (if neg then -(Real.pi / 2 ^ e.eval env aenv)
              else Real.pi / 2 ^ e.eval env aenv)) (off + q.eval env aenv))) ρ := by
  unfold idealRotations
  simp only [List.map_cons, List.map_nil, RotN.denoteSeq, Matrix.one_mul]
  have heval : (RotSym.eval env aenv off ⟨neg, e, [⟨q, PKind.z, .q⟩]⟩) =
      (⟨neg, ⟨e.eval env aenv⟩, [⟨off + q.eval env aenv, PKind.z⟩]⟩ : RotN) := by
    simp [RotSym.eval, PReg.offset]
  rw [heval]
  simp only [RotN.denote, RotN.theta, RAngleN.val]
  rw [RzDictionary.matrix_dictionary dim (off + q.eval env aenv) hq,
    RzDictionary.phase_conjugation]
  rfl

/-- Positive and negative pi phases are the same Pauli-Z matrix. This justifies erasing the
rotation sign in the depth-one frame rule, without discarding a relative phase. -/
theorem rz_pi_sign (dim Q : Nat) (hQ : Q < dim) :
    uc_eval (BaseUCom.Rz Real.pi Q : BaseUCom dim) =
      uc_eval (BaseUCom.Rz (-Real.pi) Q : BaseUCom dim) := by
  rw [FormalRV.Examples.Primer.RzDropApproximation.rz_matrix_at dim Q hQ,
    FormalRV.Examples.Primer.RzDropApproximation.rz_matrix_at dim Q hQ]
  congr 1
  funext i
  split_ifs
  · change phaseC Real.pi = phaseC (-Real.pi)
    simp [phaseC_eq]
  · rfl

/-- The depth-one Z rule implements the complete data correction, with no resource junk. -/
theorem frame_z (dim : Nat) (env : VarEnv) (aenv : ArrEnv) (off : Nat)
    (q : GExpr) (neg : Bool) (hq : off + q.eval env aenv < dim) (W : List Nat) :
    FlushCertificate.Certificate dim env aenv off [⟨neg, .lit 1, [⟨q, .z, .q⟩]⟩] W
      (Com.embedU (BaseUCom.Rz (-Real.pi) (off + q.eval env aenv))) id 0 := by
  apply exact_single
  intro ρ _
  rw [ideal_z dim env aenv off q (.lit 1) neg hq]
  cases neg with
  | false =>
    have hθ : 2 * (if false then -(Real.pi / 2 ^ GExpr.eval env aenv (.lit 1))
        else Real.pi / 2 ^ GExpr.eval env aenv (.lit 1)) = Real.pi := by
      norm_num [nexpr_eval]
      ring
    rw [hθ]
    change _ = uc_eval _ * ρ * (uc_eval _).conjTranspose
    rw [rz_pi_sign dim _ hq]
    rfl
  | true =>
    have hθ : 2 * (if true then -(Real.pi / 2 ^ GExpr.eval env aenv (.lit 1))
        else Real.pi / 2 ^ GExpr.eval env aenv (.lit 1)) = -Real.pi := by
      norm_num [nexpr_eval]
      ring
    rw [hθ]
    rfl

/-- A Pauli frame consumes no temporary records and really lowers to the data Pauli gate. -/
theorem frame_z_allocated (cfg : Placement) (st : Cursor) (aenv : ArrEnv) (dim : Nat)
    (env : VarEnv) (site q : GExpr) (neg : Bool) :
    AllocatedAs cfg st st aenv dim env
      (rotToPPM site ⟨neg, .lit 1, [⟨q, .z, .q⟩]⟩)
      (Com.embedU (BaseUCom.Rz (-Real.pi)
        (cfg.dataOff.eval env aenv + q.eval env aenv))) := by
  refine ⟨_, _, rfl, rfl, ?_⟩
  intro ρ
  simp [c_eval_useq, wireOf, nexpr_eval]

/-- Three fresh records are consumed by one quarter rotation: reset, parity, and ancilla-X.
The two source-local measurement names are rebound to the last two actual record wires. -/
def quarterAfter (cfg : Placement) (st : Cursor) : Cursor :=
  ⟨.add (.add (.add st.base (.lit 1)) (.lit 1)) (.lit 1),
    (.lit 1, .add cfg.mBase (.add (.add st.base (.lit 1)) (.lit 1))) ::
    (.lit 0, .add cfg.mBase (.add st.base (.lit 1))) :: st.cmap⟩

/-- All six wires have explicit range and separation conditions. These are physical values
after evaluating the caller's parametric placement expressions. -/
structure QuarterWires (dim Q A M rr r0 r1 : Nat) : Prop where
  q_lt : Q < dim
  a_lt : A < dim
  m_lt : M < dim
  rr_lt : rr < dim
  r0_lt : r0 < dim
  r1_lt : r1 < dim
  qa : Q ≠ A
  qm : Q ≠ M
  qrr : Q ≠ rr
  qr0 : Q ≠ r0
  qr1 : Q ≠ r1
  am : A ≠ M
  arr : A ≠ rr
  ar0 : A ≠ r0
  ar1 : A ≠ r1
  mrr : M ≠ rr
  mr0 : M ≠ r0
  mr1 : M ≠ r1
  rr0 : rr ≠ r0
  rr1 : rr ≠ r1
  r01 : r0 ≠ r1

/-- The full-register quarter-Z proof, packaged as a reusable local rotation certificate.
Its junk is the existing channel on A and the records; it contains no deferred data correction. -/
theorem quarter_z (dim : Nat) (env : VarEnv) (aenv : ArrEnv) (off : Nat)
    (q : GExpr) (A M rr r0 r1 : Nat)
    (hw : QuarterWires dim (off + q.eval env aenv) A M rr r0 r1) :
    FlushCertificate.Certificate dim env aenv off
      [⟨false, .lit 2, [⟨q, .z, .q⟩]⟩] [M, rr, r0, r1]
      (quarterRotZComC dim (off + q.eval env aenv) A M rr r0 r1)
      (qrJunk dim A rr r0 r1) 0 := by
  apply exact_single
  intro ρ hρ
  rw [ideal_z dim env aenv off q (.lit 2) false hw.q_lt]
  have hθ : 2 * (if false then -(Real.pi / 2 ^ GExpr.eval env aenv (.lit 2))
      else Real.pi / 2 ^ GExpr.eval env aenv (.lit 2)) = Real.pi / 2 := by
    norm_num [nexpr_eval]
    ring
  rw [hθ]
  exact quarterRotZ_encapsulates dim _ A M rr r0 r1
    hw.q_lt hw.a_lt hw.m_lt hw.rr_lt hw.r0_lt hw.r1_lt hw.qa hw.qm hw.qrr hw.qr0 hw.qr1
    hw.am hw.arr hw.ar0 hw.ar1 hw.mrr hw.mr0 hw.mr1 hw.rr0 hw.rr1 hw.r01 ρ hρ

/-- The production allocator really emits the command certified by `quarter_z`, at an
arbitrary symbolic resource site and allocator cursor. All software frames are in this pin. -/
theorem quarter_z_allocated (cfg : Placement) (st : Cursor) (aenv : ArrEnv) (dim : Nat)
    (env : VarEnv) (site q : GExpr) :
    AllocatedAs cfg st (quarterAfter cfg st) aenv dim env
      (rotToPPM site ⟨false, .lit 2, [⟨q, .z, .q⟩]⟩)
      (quarterRotZComC dim (cfg.dataOff.eval env aenv + q.eval env aenv)
        (cfg.ancBase.eval env aenv + site.eval env aenv) (cfg.measAnc.eval env aenv)
        (cfg.mBase.eval env aenv + st.base.eval env aenv)
        (cfg.mBase.eval env aenv + (st.base.eval env aenv + 1))
        (cfg.mBase.eval env aenv + ((st.base.eval env aenv + 1) + 1))) := by
  refine ⟨_, _, rfl, ?_, fun _ ↦ rfl⟩
  simp [Circ.mzInto, ToCirc.sGate, ToCirc.zGate, sdgGate, measPCircAtWire, frameCirc, pauliGate,
    toZBasis, fromZBasis, wireOf, Circ.toBaseCom, nexpr_eval, quarterRotZComC,
    mzIntoComC, prepYComC, measP2ComC, measP1ComC, corrZComC]

/-- Existing padded Rz matrices add their phase angles, at any valid physical data wire. -/
theorem rz_matrix_add (dim Q : Nat) (hQ : Q < dim) (α β : ℝ) :
    uc_eval (BaseUCom.Rz β Q : BaseUCom dim) * uc_eval (BaseUCom.Rz α Q : BaseUCom dim) =
      uc_eval (BaseUCom.Rz (α + β) Q : BaseUCom dim) := by
  rw [FormalRV.Examples.Primer.RzDropApproximation.rz_matrix_at dim Q hQ,
    FormalRV.Examples.Primer.RzDropApproximation.rz_matrix_at dim Q hQ,
    FormalRV.Examples.Primer.RzDropApproximation.rz_matrix_at dim Q hQ,
    Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  split_ifs
  · change phaseC β * phaseC α = phaseC (α + β)
    rw [phaseC_add, add_comm]
  · simp

/-- Channel form of angle addition; used for the final, actually applied sign frame. -/
theorem rz_channel_add (dim Q : Nat) (hQ : Q < dim) (α β : ℝ) (ρ : DensityMat dim) :
    c_eval (Com.embedU (BaseUCom.Rz β Q))
      (c_eval (Com.embedU (BaseUCom.Rz α Q)) ρ) =
      c_eval (Com.embedU (BaseUCom.Rz (α + β) Q)) ρ := by
  simp only [c_eval_embedU_conj, ← conjBy_mul, rz_matrix_add dim Q hQ]

/-- Signed quarter-Z command. The negative arm includes the unconditional Pauli frame before
the gadget returns, in addition to both record-conditioned frames in the common body. -/
noncomputable def signedQuarterZCom (dim Q A M rr r0 r1 : Nat) (neg : Bool) : BaseCom dim :=
  if neg then Com.useq (quarterRotZComC dim Q A M rr r0 r1)
    (Com.embedU (BaseUCom.Rz (-Real.pi) Q))
  else quarterRotZComC dim Q A M rr r0 r1

/-- Both signs of the quarter-Z emitter are exact, including the negative arm's final frame. -/
theorem signed_quarter_z (dim : Nat) (env : VarEnv) (aenv : ArrEnv) (off : Nat)
    (q : GExpr) (A M rr r0 r1 : Nat) (neg : Bool)
    (hw : QuarterWires dim (off + q.eval env aenv) A M rr r0 r1) :
    FlushCertificate.Certificate dim env aenv off
      [⟨neg, .lit 2, [⟨q, .z, .q⟩]⟩] [M, rr, r0, r1]
      (signedQuarterZCom dim (off + q.eval env aenv) A M rr r0 r1 neg)
      (qrJunk dim A rr r0 r1) 0 := by
  cases neg with
  | false => exact quarter_z dim env aenv off q A M rr r0 r1 hw
  | true =>
    apply exact_single
    intro ρ hρ
    simp only [signedQuarterZCom, if_true, c_eval_useq]
    rw [quarterRotZ_encapsulates dim _ A M rr r0 r1
      hw.q_lt hw.a_lt hw.m_lt hw.rr_lt hw.r0_lt hw.r1_lt hw.qa hw.qm hw.qrr hw.qr0 hw.qr1
      hw.am hw.arr hw.ar0 hw.ar1 hw.mrr hw.mr0 hw.mr1 hw.rr0 hw.rr1 hw.r01 ρ hρ,
      qrJunk_commutes_onWire hw.q_lt hw.qa hw.qrr hw.qr0 hw.qr1 (onWire_Rz dim _ _),
      rz_channel_add dim _ hw.q_lt, ideal_z dim env aenv off q (.lit 2) true hw.q_lt]
    congr 3
    norm_num [nexpr_eval]
    ring

/-- The negative branch pin explicitly includes the final software frame, while consuming
exactly the same three fresh records as the positive branch. -/
theorem signed_quarter_z_allocated (cfg : Placement) (st : Cursor) (aenv : ArrEnv) (dim : Nat)
    (env : VarEnv) (site q : GExpr) (neg : Bool) :
    AllocatedAs cfg st (quarterAfter cfg st) aenv dim env
      (rotToPPM site ⟨neg, .lit 2, [⟨q, .z, .q⟩]⟩)
      (signedQuarterZCom dim (cfg.dataOff.eval env aenv + q.eval env aenv)
        (cfg.ancBase.eval env aenv + site.eval env aenv) (cfg.measAnc.eval env aenv)
        (cfg.mBase.eval env aenv + st.base.eval env aenv)
        (cfg.mBase.eval env aenv + (st.base.eval env aenv + 1))
        (cfg.mBase.eval env aenv + ((st.base.eval env aenv + 1) + 1)) neg) := by
  cases neg with
  | false => exact quarter_z_allocated cfg st aenv dim env site q
  | true =>
    refine ⟨_, _, rfl, rfl, ?_⟩
    intro ρ
    simp [wireOf, signedQuarterZCom, quarterRotZComC, mzIntoComC, prepYComC,
      measP2ComC, measP1ComC, corrZComC, c_eval_useq, nexpr_eval]

/-- The existing quarter-rotation junk cannot conceal a data-frame correction. Once its
resource wires are forgotten, it is the identity on the retained data, under explicit clean
resource inputs. This is stronger than mere commutation with data operators. -/
theorem quarter_junk_forgotten (dim A rr r0 r1 : Nat) (hA : A < dim)
    (hr0 : r0 < dim) (hr1 : r1 < dim) (hr1A : r1 ≠ A)
    (data : List Nat) (hAd : A ∉ data) (hr0d : r0 ∉ data) (hr1d : r1 ∉ data)
    (ρ : DensityMat dim) (hρ : CleanOn dim [A, rr] ρ) :
    forgetRest dim (restWires dim data) (qrJunk dim A rr r0 r1 ρ) =
      forgetRest dim (restWires dim data) ρ := by
  apply FormalRV.QParamPPM.JunkForget.forgetRest_qrJunk dim A rr r0 r1 hA hr1A
  · simp [restWires, hA, hAd]
  · simp [restWires, hr0, hr0d]
  · simp [restWires, hr1, hr1d]
  · exact hρ A (by simp)
  · exact hρ rr (by simp)

#verify_clean FormalRV.QParamSpecPPM.BuiltinRotationCapsules.exact_single
#verify_clean FormalRV.QParamSpecPPM.BuiltinRotationCapsules.ideal_depth_zero
#verify_clean FormalRV.QParamSpecPPM.BuiltinRotationCapsules.depth_zero
#verify_clean FormalRV.QParamSpecPPM.BuiltinRotationCapsules.depth_zero_realizes
#verify_clean FormalRV.QParamSpecPPM.BuiltinRotationCapsules.ideal_z
#verify_clean FormalRV.QParamSpecPPM.BuiltinRotationCapsules.frame_z
#verify_clean FormalRV.QParamSpecPPM.BuiltinRotationCapsules.frame_z_allocated
#verify_clean FormalRV.QParamSpecPPM.BuiltinRotationCapsules.quarter_z
#verify_clean FormalRV.QParamSpecPPM.BuiltinRotationCapsules.quarter_z_allocated
#verify_clean FormalRV.QParamSpecPPM.BuiltinRotationCapsules.rz_channel_add
#verify_clean FormalRV.QParamSpecPPM.BuiltinRotationCapsules.signed_quarter_z
#verify_clean FormalRV.QParamSpecPPM.BuiltinRotationCapsules.signed_quarter_z_allocated
#verify_clean FormalRV.QParamSpecPPM.BuiltinRotationCapsules.quarter_junk_forgotten

end FormalRV.QParamSpecPPM.BuiltinRotationCapsules
