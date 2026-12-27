import FormalRV.Descent.Passes.CczLeaf.Text

/-!
# The `|CCZ>` template at one parameter point: its allocation

The scoped instruction list `cczList` allocates to an explicit command (`ccz_allocated`): three
resets and `H, H, CCX, H`; six recorded Pauli measurements; three frames, three `CZ` blocks of
three quarter gadgets and three doubly controlled frames, each under its record.  The allocator
uses 36 emitter records.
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

/-- **A record-controlled block**: the body's command under the record's wire. -/
theorem AllocatedAs.condM {cfg : Placement} {st st' : ACursor} {ae : ArrEnv} {dim : Nat}
    {env : VarEnv} {p : QParamPPMAST} {C : BaseCom dim} (name wire : GExpr)
    (hlookup : (st.cmap.find? (fun e ↦ e.1 == name)).map Prod.snd = some wire)
    (h : AllocatedAs cfg st st' ae dim env p C) :
    AllocatedAs cfg st st' ae dim env (.cond ⟨name, .m⟩ p)
      (Com.meas (wire.eval env ae) C Com.cskip) := by
  obtain ⟨c, actual, ha, hd, he⟩ := h
  refine ⟨Circ.cif wire c, Com.meas (wire.eval env ae) actual Com.cskip, ?_, ?_, fun ρ ↦ ?_⟩
  · simp only [allocCircAt, hlookup, ha, Option.map_some]
  · simp only [Circ.toBaseCom, hd]
  · simp only [c_eval_meas, he]

section

variable (cfg : Placement) (st : ACursor) (ae : ArrEnv) (dim : Nat) (env : VarEnv)

/-- The cursor after a `|CCZ>`: three emitter records. -/
def afterCcz (st : ACursor) : ACursor := ⟨.add st.base (.lit 3), st.cmap⟩

/-- The command `prepare |CCZ> -> anc[site]` allocates to. -/
noncomputable def cczPrepCom (site : GExpr) : BaseCom dim :=
  let A := fun i : Nat ↦ cfg.ancBase.eval env ae + (site.eval env ae + i)
  let R := fun i : Nat ↦ cfg.mBase.eval env ae + (st.base.eval env ae + i)
  Com.useq (mzIntoComC dim (cfg.ancBase.eval env ae + site.eval env ae)
      (cfg.mBase.eval env ae + st.base.eval env ae))
    (Com.useq (mzIntoComC dim (A 1) (R 1))
      (Com.useq (mzIntoComC dim (A 2) (R 2))
        (Com.useq (Com.embedU (BaseUCom.H (cfg.ancBase.eval env ae + site.eval env ae)))
          (Com.useq (Com.embedU (BaseUCom.H (A 1)))
            (Com.useq (Com.embedU (BaseUCom.CCX (cfg.ancBase.eval env ae + site.eval env ae)
                (A 1) (A 2)))
              (Com.embedU (BaseUCom.H (A 2))))))))

theorem prep_ccz_allocated (site : GExpr) :
    AllocatedAs cfg st (afterCcz st) ae dim env (.prepMagic .cczState site)
      (cczPrepCom cfg st ae dim env site) := by
  refine ⟨_, _, rfl, ?_, fun _ ↦ rfl⟩
  simp [Circ.mzInto, Circ.toBaseCom, FormalRV.Symbolic.NExpr.eval, mzIntoComC,
    cczPrepCom]

/-- The cursor after a recorded measurement into the key `key`. -/
def afterMeas (st : ACursor) (key : GExpr) : ACursor :=
  ⟨.add st.base (.lit 1), (key, .add cfg.mBase st.base) :: st.cmap⟩

variable (m : Nat → GExpr)

/-- The cursor after the `|CCZ>` and the first `k` measurements. -/
def cczC : Nat → ACursor
  | 0 => afterCcz st
  | k + 1 => afterMeas cfg (cczC k) (m k)

/-- The cursor after one `CZ` block with keys `m 0 … m 5`. -/
def czAfter (s : ACursor) (m : Nat → GExpr) : ACursor :=
  NamedQuarterAllocation.after cfg (NamedQuarterAllocation.after cfg
    (NamedQuarterAllocation.after cfg s (m 0) (m 1)) (m 2) (m 3)) (m 4) (m 5)

/-- The command one `CZ` block allocates to. -/
noncomputable def czCom (s : ACursor) (site m : Nat → GExpr) (u v : GExpr) : BaseCom dim :=
  Com.useq (GenericQuarterCapsule.signedQuarter cfg s ae dim env (site 0)
      ⟨true, .lit 2, [⟨u, .z, .q⟩]⟩)
    (Com.useq (GenericQuarterCapsule.signedQuarter cfg
        (NamedQuarterAllocation.after cfg s (m 0) (m 1)) ae dim env (site 1)
        ⟨true, .lit 2, [⟨v, .z, .q⟩]⟩)
      (GenericQuarterCapsule.signedQuarter cfg
        (NamedQuarterAllocation.after cfg (NamedQuarterAllocation.after cfg s (m 0) (m 1))
          (m 2) (m 3)) ae dim env (site 2) ⟨false, .lit 2, [⟨u, .z, .q⟩, ⟨v, .z, .q⟩]⟩))

theorem cz_allocated (s : ACursor) (site m : Nat → GExpr) (u v : GExpr)
    (h01 : m 0 ≠ m 1) (h23 : m 2 ≠ m 3) (h45 : m 4 ≠ m 5) :
    AllocatedAs cfg s (czAfter cfg s m) ae dim env
      (QParamPPMAST.seqAll (czList site m u v)) (czCom cfg ae dim env s site m u v) :=
  QParamSpecPPM.ContextualAllocation.AllocatedAs.seqAll_append _ _ (NamedQuarterAllocation.allocated cfg s ae dim env (site 0) _ _ h01 _)
    (QParamSpecPPM.ContextualAllocation.AllocatedAs.seqAll_append _ _ (NamedQuarterAllocation.allocated cfg _ ae dim env (site 1) _ _ h23 _)
      (NamedQuarterAllocation.allocated cfg _ ae dim env (site 2) _ _ h45 _))

/-- The cursors after each `CZ` block. -/
def cczB1 : ACursor := czAfter cfg (cczC cfg st m 6) (fun i ↦ m (6 + i))
def cczB2 : ACursor := czAfter cfg (cczB1 cfg st m) (fun i ↦ m (12 + i))
/-- The cursor after the whole template. -/
def cczAfter : ACursor := czAfter cfg (cczB2 cfg st m) (fun i ↦ m (18 + i))

/-- The wire of the record the `k`-th measurement writes. -/
def cczRec (k : Nat) : GExpr := .add cfg.mBase (cczC cfg st m k).base

variable (site : Nat → GExpr) (a b c : GExpr)

/-- The frame `Z` on a data operand. -/
noncomputable def zFrame (x : GExpr) : BaseCom dim :=
  frameCom ae dim env cfg.ancBase cfg.dataOff [⟨x, .z, .q⟩]

/-- The command the scoped `|CCZ>` template allocates to. -/
noncomputable def cczAllocCom : BaseCom dim :=
  let M := cfg.measAnc.eval env ae
  let W := fun k : Nat ↦ (cczRec cfg st m k).eval env ae
  let G := groundAxis cfg.ancBase cfg.dataOff ae env
  let F := zFrame cfg ae dim env
  Com.useq (cczPrepCom cfg st ae dim env (site 0))
    (Com.useq (measurementCom dim M (W 0) (G [⟨a, .z, .q⟩, ⟨site 0, .z, .anc⟩]))
    (Com.useq (measurementCom dim M (W 1) (G [⟨b, .z, .q⟩, ⟨site 1, .z, .anc⟩]))
    (Com.useq (measurementCom dim M (W 2) (G [⟨c, .z, .q⟩, ⟨site 2, .z, .anc⟩]))
    (Com.useq (measurementCom dim M (W 3) (G [⟨site 0, .x, .anc⟩]))
    (Com.useq (measurementCom dim M (W 4) (G [⟨site 1, .x, .anc⟩]))
    (Com.useq (measurementCom dim M (W 5) (G [⟨site 2, .x, .anc⟩]))
    (Com.useq (Com.meas (W 3) (F a) Com.cskip)
    (Com.useq (Com.meas (W 4) (F b) Com.cskip)
    (Com.useq (Com.meas (W 5) (F c) Com.cskip)
    (Com.useq (Com.meas (W 0) (czCom cfg ae dim env (cczC cfg st m 6) (fun i ↦ site (3 + i))
        (fun i ↦ m (6 + i)) b c) Com.cskip)
    (Com.useq (Com.meas (W 1) (czCom cfg ae dim env (cczB1 cfg st m) (fun i ↦ site (6 + i))
        (fun i ↦ m (12 + i)) a c) Com.cskip)
    (Com.useq (Com.meas (W 2) (czCom cfg ae dim env (cczB2 cfg st m) (fun i ↦ site (9 + i))
        (fun i ↦ m (18 + i)) a b) Com.cskip)
    (Com.useq (Com.meas (W 0) (Com.meas (W 1) (F c) Com.cskip) Com.cskip)
    (Com.useq (Com.meas (W 0) (Com.meas (W 2) (F b) Com.cskip) Com.cskip)
      (Com.meas (W 1) (Com.meas (W 2) (F a) Com.cskip) Com.cskip)))))))))))))))

/-- **The scoped `|CCZ>` template allocates to `cczAllocCom`**, for distinct keys. -/
theorem ccz_allocated (hm : Function.Injective m) :
    AllocatedAs cfg st (cczAfter cfg st m) ae dim env
      (QParamPPMAST.seqAll (cczList site m a b c))
      (cczAllocCom cfg st ae dim env m site a b c) := by
  have hne : ∀ i j : Nat, i ≠ j → (m i == m j) = false := fun i j h ↦ by
    simp [hm.eq_iff, h]
  have hp := prep_ccz_allocated cfg st ae dim env (site 0)
  have k0 := meas_pauli_allocated cfg (cczC cfg st m 0) ae dim env
    [⟨a, .z, .q⟩, ⟨site 0, .z, .anc⟩] (m 0)
  have k1 := meas_pauli_allocated cfg (cczC cfg st m 1) ae dim env
    [⟨b, .z, .q⟩, ⟨site 1, .z, .anc⟩] (m 1)
  have k2 := meas_pauli_allocated cfg (cczC cfg st m 2) ae dim env
    [⟨c, .z, .q⟩, ⟨site 2, .z, .anc⟩] (m 2)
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
    (frame_allocated cfg (cczC cfg st m 6) ae dim env [⟨c, .z, .q⟩])
  have b1 := AllocatedAs.condM (m 0) _ (l6 0 (by omega))
    (cz_allocated cfg ae dim env (cczC cfg st m 6) (fun i ↦ site (3 + i))
      (fun i ↦ m (6 + i)) b c (fun h ↦ by simpa using! hm h) (fun h ↦ by simpa using! hm h)
      (fun h ↦ by simpa using! hm h))
  have l1 : ∀ k, k < 6 → ((cczB1 cfg st m).cmap.find? (fun e ↦ e.1 == m k)).map Prod.snd =
      some (cczRec cfg st m k) := by
    intro k hk
    interval_cases k <;>
      simp [cczB1, czAfter, NamedQuarterAllocation.after, NamedQuarterAllocation.afterJoint,
        GenericRotationAllocation.afterPrep, cczC, afterMeas, cczRec, hne]
  have b2 := AllocatedAs.condM (m 1) _ (l1 1 (by omega))
    (cz_allocated cfg ae dim env (cczB1 cfg st m) (fun i ↦ site (6 + i))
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
    (l3 1 (by omega)) (frame_allocated cfg (cczAfter cfg st m) ae dim env [⟨c, .z, .q⟩]))
  have d2 := AllocatedAs.condM (m 0) _ (l3 0 (by omega)) (AllocatedAs.condM (m 2) _
    (l3 2 (by omega)) (frame_allocated cfg (cczAfter cfg st m) ae dim env [⟨b, .z, .q⟩]))
  have d3 := AllocatedAs.condM (m 1) _ (l3 1 (by omega)) (AllocatedAs.condM (m 2) _
    (l3 2 (by omega)) (frame_allocated cfg (cczAfter cfg st m) ae dim env [⟨a, .z, .q⟩]))
  exact hp.app (k0.app (k1.app (k2.app (k3.app (k4.app (k5.app (f3.app (f4.app (f5.app
    (b1.app (b2.app (b3.app (d1.app (d2.app d3))))))))))))))

end

end FormalRV.Descent.Passes
