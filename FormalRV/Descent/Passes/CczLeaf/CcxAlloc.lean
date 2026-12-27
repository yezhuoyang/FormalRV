import FormalRV.Descent.Passes.CczLeaf.Alloc
import FormalRV.Descent.Passes.CczLeaf.CcxText

/-!
# The S-CCX template at one parameter point: its allocation

`ccxList` allocates to `ccxAllocCom` (`ccx_allocated`): the `|CCZ>` template's allocation with the
target read in X, its frames `X`, and the fix-ups `CNOT(b,t)`, `CNOT(a,t)` as three quarter
gadgets, joint first (`cnotCom`, `cnot_allocated`).  36 emitter records, as for `|CCZ>`.
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ScopedCalls FormalRV.QParamPPM.ToCirc
open FormalRV.QParamSpecPPM
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpecPPM.ContextualAllocation (Placement AllocatedAs)
open FormalRV.QParamPPM.PauliBasisPin (groundAxis measurementCom meas_pauli_allocated)
open FormalRV.QParamSpecPPM.FrameDictionary (frameCom)
open FormalRV.QParamSpecPPM.GenericRotationAllocation (frame_allocated)
open FormalRV.QParamPPM.QuarterRotEncapsulation (mzIntoComC)

local notation "ACursor" => FormalRV.QParamSpecPPM.ContextualAllocation.Cursor

section

variable (cfg : Placement) (st : ACursor) (ae : ArrEnv) (dim : Nat) (env : VarEnv)
variable (m : Nat → GExpr)

/-- The command one `CNOT` block allocates to: joint quarter first. -/
noncomputable def cnotCom (s : ACursor) (site m : Nat → GExpr) (u v : GExpr) : BaseCom dim :=
  Com.useq (GenericQuarterCapsule.signedQuarter cfg s ae dim env (site 0)
      ⟨false, .lit 2, [⟨u, .z, .q⟩, ⟨v, .x, .q⟩]⟩)
    (Com.useq (GenericQuarterCapsule.signedQuarter cfg
        (NamedQuarterAllocation.after cfg s (m 0) (m 1)) ae dim env (site 1)
        ⟨true, .lit 2, [⟨u, .z, .q⟩]⟩)
      (GenericQuarterCapsule.signedQuarter cfg
        (NamedQuarterAllocation.after cfg (NamedQuarterAllocation.after cfg s (m 0) (m 1))
          (m 2) (m 3)) ae dim env (site 2) ⟨true, .lit 2, [⟨v, .x, .q⟩]⟩))

theorem cnot_allocated (s : ACursor) (site m : Nat → GExpr) (u v : GExpr)
    (h01 : m 0 ≠ m 1) (h23 : m 2 ≠ m 3) (h45 : m 4 ≠ m 5) :
    AllocatedAs cfg s (czAfter cfg s m) ae dim env
      (QParamPPMAST.seqAll (cnotList site m u v)) (cnotCom cfg ae dim env s site m u v) :=
  QParamSpecPPM.ContextualAllocation.AllocatedAs.seqAll_append _ _ (NamedQuarterAllocation.allocated cfg s ae dim env (site 0) _ _ h01 _)
    (QParamSpecPPM.ContextualAllocation.AllocatedAs.seqAll_append _ _ (NamedQuarterAllocation.allocated cfg _ ae dim env (site 1) _ _ h23 _)
      (NamedQuarterAllocation.allocated cfg _ ae dim env (site 2) _ _ h45 _))

variable (site : Nat → GExpr) (a b c : GExpr)

/-- The frame `X` on a data operand. -/
noncomputable def xFrame (x : GExpr) : BaseCom dim :=
  frameCom ae dim env cfg.ancBase cfg.dataOff [⟨x, .x, .q⟩]

/-- The command the scoped S-CCX template allocates to. -/
noncomputable def ccxAllocCom : BaseCom dim :=
  let M := cfg.measAnc.eval env ae
  let W := fun k : Nat ↦ (cczRec cfg st m k).eval env ae
  let G := groundAxis cfg.ancBase cfg.dataOff ae env
  let F := zFrame cfg ae dim env
  Com.useq (cczPrepCom cfg st ae dim env (site 0))
    (Com.useq (measurementCom dim M (W 0) (G [⟨a, .z, .q⟩, ⟨site 0, .z, .anc⟩]))
    (Com.useq (measurementCom dim M (W 1) (G [⟨b, .z, .q⟩, ⟨site 1, .z, .anc⟩]))
    (Com.useq (measurementCom dim M (W 2) (G [⟨c, .x, .q⟩, ⟨site 2, .z, .anc⟩]))
    (Com.useq (measurementCom dim M (W 3) (G [⟨site 0, .x, .anc⟩]))
    (Com.useq (measurementCom dim M (W 4) (G [⟨site 1, .x, .anc⟩]))
    (Com.useq (measurementCom dim M (W 5) (G [⟨site 2, .x, .anc⟩]))
    (Com.useq (Com.meas (W 3) (F a) Com.cskip)
    (Com.useq (Com.meas (W 4) (F b) Com.cskip)
    (Com.useq (Com.meas (W 5) (xFrame cfg ae dim env c) Com.cskip)
    (Com.useq (Com.meas (W 0) (cnotCom cfg ae dim env (cczC cfg st m 6) (fun i ↦ site (3 + i))
        (fun i ↦ m (6 + i)) b c) Com.cskip)
    (Com.useq (Com.meas (W 1) (cnotCom cfg ae dim env (cczB1 cfg st m) (fun i ↦ site (6 + i))
        (fun i ↦ m (12 + i)) a c) Com.cskip)
    (Com.useq (Com.meas (W 2) (czCom cfg ae dim env (cczB2 cfg st m) (fun i ↦ site (9 + i))
        (fun i ↦ m (18 + i)) a b) Com.cskip)
    (Com.useq (Com.meas (W 0) (Com.meas (W 1) (xFrame cfg ae dim env c) Com.cskip) Com.cskip)
    (Com.useq (Com.meas (W 0) (Com.meas (W 2) (F b) Com.cskip) Com.cskip)
      (Com.meas (W 1) (Com.meas (W 2) (F a) Com.cskip) Com.cskip)))))))))))))))

/-- **The scoped S-CCX template allocates to `ccxAllocCom`**, for distinct keys. -/
theorem ccx_allocated (hm : Function.Injective m) :
    AllocatedAs cfg st (cczAfter cfg st m) ae dim env
      (QParamPPMAST.seqAll (ccxList site m a b c))
      (ccxAllocCom cfg st ae dim env m site a b c) := by
  have hne : ∀ i j : Nat, i ≠ j → (m i == m j) = false := fun i j h ↦ by
    simp [hm.eq_iff, h]
  have hp := prep_ccz_allocated cfg st ae dim env (site 0)
  have k0 := meas_pauli_allocated cfg (cczC cfg st m 0) ae dim env
    [⟨a, .z, .q⟩, ⟨site 0, .z, .anc⟩] (m 0)
  have k1 := meas_pauli_allocated cfg (cczC cfg st m 1) ae dim env
    [⟨b, .z, .q⟩, ⟨site 1, .z, .anc⟩] (m 1)
  have k2 := meas_pauli_allocated cfg (cczC cfg st m 2) ae dim env
    [⟨c, .x, .q⟩, ⟨site 2, .z, .anc⟩] (m 2)
  have k3 := meas_pauli_allocated cfg (cczC cfg st m 3) ae dim env [⟨site 0, .x, .anc⟩] (m 3)
  have k4 := meas_pauli_allocated cfg (cczC cfg st m 4) ae dim env [⟨site 1, .x, .anc⟩] (m 4)
  have k5 := meas_pauli_allocated cfg (cczC cfg st m 5) ae dim env [⟨site 2, .x, .anc⟩] (m 5)
  have l6 : ∀ k, k < 6 → ((cczC cfg st m 6).cmap.find? (fun e ↦ e.1 == m k)).map Prod.snd =
      some (cczRec cfg st m k) := by
    intro k hk
    interval_cases k <;> simp [cczC, afterMeas, cczRec, hne]
  have f3 := AllocatedAs.condM (m 3) _ (l6 3 (by omega))
    (frame_allocated cfg (cczC cfg st m 6) ae dim env [⟨a, .z, .q⟩])
  have f4 := AllocatedAs.condM (m 4) _ (l6 4 (by omega))
    (frame_allocated cfg (cczC cfg st m 6) ae dim env [⟨b, .z, .q⟩])
  have f5 := AllocatedAs.condM (m 5) _ (l6 5 (by omega))
    (frame_allocated cfg (cczC cfg st m 6) ae dim env [⟨c, .x, .q⟩])
  have b1 := AllocatedAs.condM (m 0) _ (l6 0 (by omega))
    (cnot_allocated cfg ae dim env (cczC cfg st m 6) (fun i ↦ site (3 + i))
      (fun i ↦ m (6 + i)) b c (fun h ↦ by simpa using! hm h) (fun h ↦ by simpa using! hm h)
      (fun h ↦ by simpa using! hm h))
  have l1 : ∀ k, k < 6 → ((cczB1 cfg st m).cmap.find? (fun e ↦ e.1 == m k)).map Prod.snd =
      some (cczRec cfg st m k) := by
    intro k hk
    interval_cases k <;>
      simp [cczB1, czAfter, NamedQuarterAllocation.after, NamedQuarterAllocation.afterJoint,
        GenericRotationAllocation.afterPrep, cczC, afterMeas, cczRec, hne]
  have b2 := AllocatedAs.condM (m 1) _ (l1 1 (by omega))
    (cnot_allocated cfg ae dim env (cczB1 cfg st m) (fun i ↦ site (6 + i))
      (fun i ↦ m (12 + i)) a c (fun h ↦ by simpa using! hm h) (fun h ↦ by simpa using! hm h)
      (fun h ↦ by simpa using! hm h))
  have l2 : ∀ k, k < 6 → ((cczB2 cfg st m).cmap.find? (fun e ↦ e.1 == m k)).map Prod.snd =
      some (cczRec cfg st m k) := by
    intro k hk
    interval_cases k <;>
      simp [cczB2, cczB1, czAfter, NamedQuarterAllocation.after,
        NamedQuarterAllocation.afterJoint, GenericRotationAllocation.afterPrep, cczC, afterMeas,
        cczRec, hne]
  have b3 := AllocatedAs.condM (m 2) _ (l2 2 (by omega))
    (cz_allocated cfg ae dim env (cczB2 cfg st m) (fun i ↦ site (9 + i))
      (fun i ↦ m (18 + i)) a b (fun h ↦ by simpa using! hm h) (fun h ↦ by simpa using! hm h)
      (fun h ↦ by simpa using! hm h))
  have l3 : ∀ k, k < 6 → ((cczAfter cfg st m).cmap.find? (fun e ↦ e.1 == m k)).map Prod.snd =
      some (cczRec cfg st m k) := by
    intro k hk
    interval_cases k <;>
      simp [cczAfter, cczB2, cczB1, czAfter, NamedQuarterAllocation.after,
        NamedQuarterAllocation.afterJoint, GenericRotationAllocation.afterPrep, cczC, afterMeas,
        cczRec, hne]
  have d1 := AllocatedAs.condM (m 0) _ (l3 0 (by omega)) (AllocatedAs.condM (m 1) _
    (l3 1 (by omega)) (frame_allocated cfg (cczAfter cfg st m) ae dim env [⟨c, .x, .q⟩]))
  have d2 := AllocatedAs.condM (m 0) _ (l3 0 (by omega)) (AllocatedAs.condM (m 2) _
    (l3 2 (by omega)) (frame_allocated cfg (cczAfter cfg st m) ae dim env [⟨b, .z, .q⟩]))
  have d3 := AllocatedAs.condM (m 1) _ (l3 1 (by omega)) (AllocatedAs.condM (m 2) _
    (l3 2 (by omega)) (frame_allocated cfg (cczAfter cfg st m) ae dim env [⟨a, .z, .q⟩]))
  exact hp.app (k0.app (k1.app (k2.app (k3.app (k4.app (k5.app (f3.app (f4.app (f5.app
    (b1.app (b2.app (b3.app (d1.app (d2.app d3))))))))))))))

end

end FormalRV.Descent.Passes
