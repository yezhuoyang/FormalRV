import FormalRV.QParamSpecPPM.ScopedPackets.SingleZMeasurement
import FormalRV.QParamSpecPPM.Capsules.GenericRotationAllocation
import FormalRV.QParamSpecPPM.Allocator.AllocatedLoops
import FormalRV.QParamSpecPPM.Certificates.ExactLoop

/-! The actual printed readout cell: Z parity measurement into a source record, followed
by its locally applied X frame. Its clean syndrome is returned for the next VM operation. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.RecordedReadout

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc FormalRV.QParamPPM.PauliBasisPin
open FormalRV.QParamPPM.QuarterRotEncapsulation FormalRV.QParamPPM.MeasureResetCore
open FormalRV.QParamSpecPPM.ContextualAllocation FormalRV.QParamSpecPPM.FrameDictionary
open FormalRV.QParamSpecPPM.Junk FormalRV.QParamSpecPPM.StructuralApproximation

def body (q r : GExpr) : QParamPPMAST :=
  .app (.measP [⟨q, .z, .q⟩] ⟨r, .c⟩) (.cond ⟨r, .c⟩ (.frameP [⟨q, .x, .q⟩]))

noncomputable def command (dim q M r : Nat) : BaseCom dim :=
  Com.useq (measurementCom dim M r [⟨q, .z⟩])
    (Com.meas r (Com.embedU (BaseUCom.X q)) Com.cskip)

theorem allocated (cfg : Placement) (st : Cursor) (aenv : ArrEnv) (dim : Nat)
    (env : VarEnv) (q r : GExpr) :
    AllocatedAs cfg st st aenv dim env (body q r)
      (command dim (cfg.dataOff.eval env aenv + q.eval env aenv)
        (cfg.measAnc.eval env aenv) (r.eval env aenv)) := by
  obtain ⟨C, hC, he⟩ := meas_pauli_pin cfg.ancBase cfg.dataOff cfg.measAnc r aenv dim env
    [⟨q, .z, .q⟩]
  have hm : AllocatedAs cfg st st aenv dim env (.measP [⟨q, .z, .q⟩] ⟨r, .c⟩)
      (measurementCom dim (cfg.measAnc.eval env aenv) (r.eval env aenv)
        [⟨cfg.dataOff.eval env aenv + q.eval env aenv, .z⟩]) := by
    refine ⟨_, C, rfl, hC, ?_⟩
    simpa only [groundAxis, List.map_cons, List.map_nil, wireOf, nexpr_eval] using he
  have hf : AllocatedAs cfg st st aenv dim env (.cond ⟨r, .c⟩ (.frameP [⟨q, .x, .q⟩]))
      (Com.meas (r.eval env aenv)
        (Com.embedU (BaseUCom.X (cfg.dataOff.eval env aenv + q.eval env aenv))) Com.cskip) := by
    refine ⟨Circ.cif r (frameCirc cfg.ancBase cfg.dataOff [⟨q, .x, .q⟩]),
      Com.meas (r.eval env aenv)
        (frameCom aenv dim env cfg.ancBase cfg.dataOff [⟨q, .x, .q⟩]) Com.cskip,
      rfl, ?_, ?_⟩
    · simp only [Circ.toBaseCom, frameCirc_lower]
    · intro ρ
      simp only [frameCom, pauliCom, wireOf, nexpr_eval, List.foldl_cons, List.foldl_nil,
        c_eval_meas, c_eval_useq, c_eval_skip]
  exact hm.app hf

theorem exact_channel (dim q M r : Nat) (hq : q < dim) (hM : M < dim)
    (hMq : M ≠ q) (hrq : r ≠ q) (hrM : r ≠ M)
    (ρ : DensityMat dim) (hρ : CleanOn dim [M] ρ) :
    c_eval (command dim q M r) ρ = c_eval (mzIntoComC dim q r) ρ := by
  unfold command
  rw [c_eval_useq,
    SingleZMeasurement.channel dim q M r
      hq hM hMq hrq hrM ρ (hρ M (by simp))]
  rfl

theorem preserves_clean (dim q M r : Nat) (hq : q < dim) (hM : M < dim)
    (hMq : M ≠ q) (hrq : r ≠ q) (hrM : r ≠ M) (W : List Nat)
    (hW : ∀ w ∈ W, w < dim ∧ w ≠ q ∧ w ≠ r)
    (ρ : DensityMat dim) (hρ : CleanOn dim [M] ρ) (hV : CleanOn dim W ρ) :
    CleanOn dim W (c_eval (command dim q M r) ρ) := by
  rw [exact_channel dim q M r hq hM hMq hrq hrM ρ hρ]
  apply cleanOn_c_eval_of_fresh (fun w hw => (hW w hw).1) _ ?_ hV
  intro w hw
  exact ⟨⟨(hW w hw).2.1, (hW w hw).2.2, trivial⟩,
    (hW w hw).2.2, (hW w hw).2.1, trivial⟩

/-- The whole readout loop has zero error, including arbitrary entangled spectators. -/
theorem loop_lowering (dim n M : Nat) (Q R : Nat → Nat) (hM : M < dim)
    (hQ : ∀ k < n, Q k < dim ∧ M ≠ Q k)
    (hR : ∀ k < n, R k ≠ Q k ∧ R k ≠ M) :
    LowersUpToJunkOn [M]
      ((List.range n).foldl (fun c k => Com.useq c (command dim (Q k) M (R k))) Com.cskip)
      ((List.range n).foldl (fun c k => Com.useq c (mzIntoComC dim (Q k) (R k))) Com.cskip)
      id := by
  have h : ExactLoopConditions (List.range n)
      (fun k => command dim (Q k) M (R k)) (fun k => mzIntoComC dim (Q k) (R k))
      (fun _ => id) (fun _ => [M]) [M] := by
    refine ⟨fun _ _ _ _ _ => rfl, ?_, fun _ _ _ h => h⟩
    intro k hk j _ _ ρ hρ hV
    have hk := List.mem_range.mp hk
    apply preserves_clean dim (Q k) M (R k) (hQ k hk).1 hM (hQ k hk).2
      (hR k hk).1 (hR k hk).2 [M] ?_ ρ hρ hV
    intro w hw
    obtain rfl := List.mem_singleton.mp hw
    exact ⟨hM, (hQ k hk).2, Ne.symm (hR k hk).2⟩
  have hl := h.fold List.nodup_range (fun k hk =>
    approxLowersUpToJunkOn_of_exact (exact_channel dim (Q k) M (R k)
      (hQ k (List.mem_range.mp hk)).1 hM (hQ k (List.mem_range.mp hk)).2
      (hR k (List.mem_range.mp hk)).1 (hR k (List.mem_range.mp hk)).2))
  have hj : junkFoldL (fun _ : Nat => (id : DensityMat dim → DensityMat dim))
      (List.range n) id = id := by
    have hall : ∀ xs : List Nat,
        junkFoldL (fun _ : Nat => (id : DensityMat dim → DensityMat dim)) xs id = id := by
      intro xs
      induction xs with
      | nil => rfl
      | cons x xs ih => simpa only [junkFoldL, Function.id_comp] using ih
    exact hall _
  rw [hj] at hl
  exact approxLowersUpToJunkOn_zero_iff.mp hl

#verify_clean allocated
#verify_clean exact_channel
#verify_clean loop_lowering

end FormalRV.QParamSpecPPM.RecordedReadout
