import FormalRV.Descent.Passes.CczLeaf.CcxAlloc
import FormalRV.Descent.Passes.CczLeaf.Channel
import FormalRV.QParamPPM.CczTeleport.Ccx.CcxFacts
import FormalRV.QParamPPM.CczTeleport.Fresh

/-!
# The S-CCX template at one parameter point: its channel

An allocated `CNOT` block is the joint-first `CZ` block conjugated by `H` on the target
(`hrel_cnot`); with this, the allocated S-CCX template is `CCX` on its operands followed by junk
(`ccx_lowering`).
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ScopedCalls FormalRV.QParamPPM.ToCirc
open FormalRV.QParamSpecPPM
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpecPPM.ContextualAllocation (Placement AllocatedAs)
open FormalRV.QParamPPM.PauliBasisPin (groundAxis measurementCom)
open FormalRV.QParamSpecPPM.FrameDictionary (frameCom frameCom_channel pauliCom)
open FormalRV.QParamPPM.QuarterRotEncapsulation (mzIntoComC)
open FormalRV.QParamPPM.PauliBasisConjugation (paulis)
open FormalRV.QParamPPM.CczTeleport
open FormalRV.QParamPPM.MeasureResetCore FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamPPM.QuarterRotEncapsulation
open FormalRV.QParamPPM.GenericQuarterChannel FormalRV.QParamPPM.GenericQuarterProduction
open FormalRV.QParamPPM.PauliMeasurementChannel
open FormalRV.QParamPPM.PauliBasisConjugation FormalRV.QParamPPM.PauliProductResources
open FormalRV.QParamSpecPPM.RegionComposition (pool mem_pool)

local notation "ACursor" => FormalRV.QParamSpecPPM.ContextualAllocation.Cursor

section

variable (cfg : Placement) (ae : ArrEnv) (dim : Nat) (env : VarEnv)

/-- Two channels conjugating by `A` and by `H_t A H_t` are related by `H` on `t`. -/
theorem hrel_of_conj {t : Nat} (ht : t < dim) {F' F : BaseCom dim} (A A' : Square dim)
    (hF' : ∀ σ, c_eval F' σ = conjBy A' σ) (hF : ∀ σ, c_eval F σ = conjBy A σ)
    (h : hP dim t * A * hP dim t = A') : HRel t F' F := by
  intro σ
  rw [hF', hF, ← conjBy_mul, ← conjBy_mul, ← h]

theorem fresh_frameCom (t : Nat) (P : List PFactorS)
    (hP : ∀ f ∈ P, (FormalRV.QParamPPM.ToCirc.wireOf cfg.ancBase cfg.dataOff f).eval env ae ≠ t) :
    ComFresh t (frameCom ae dim env cfg.ancBase cfg.dataOff P) := by
  refine fresh_foldl t _ P _ trivial (fun f hf ↦ ?_)
  have h := hP f hf
  cases hk : f.kind <;>
    simp [pauliCom, ComFresh, BaseUCom.is_fresh, BaseUCom.X, BaseUCom.Rz, Ne.symm h]

theorem xFrame_pad (x : GExpr) (ρ : DensityMat dim) :
    c_eval (xFrame cfg ae dim env x) ρ =
      conjBy (pad_u dim (cfg.dataOff.eval env ae + x.eval env ae) σx) ρ := by
  rw [xFrame, frameCom_channel, ← GenericQuarterCapsule.paulis_ground]
  simp [groundAxis, wireOf, FormalRV.Symbolic.NExpr.eval, conjBy, paulis_cons,
    FormalRV.QParamSpecPPM.GateDictionary.pauliMatrix]

theorem zxFrame_paulis (u v : GExpr) (ρ : DensityMat dim) :
    c_eval (frameCom ae dim env cfg.ancBase cfg.dataOff [⟨u, .z, .q⟩, ⟨v, .x, .q⟩]) ρ =
      conjBy (paulis dim [⟨cfg.dataOff.eval env ae + u.eval env ae, .z⟩,
        ⟨cfg.dataOff.eval env ae + v.eval env ae, .x⟩]) ρ := by
  rw [frameCom_channel, ← GenericQuarterCapsule.paulis_ground]
  simp [groundAxis, wireOf, FormalRV.Symbolic.NExpr.eval, conjBy]

/-- ★ One `CNOT` block's allocated command, at its wires. -/
theorem cnotCom_eq (s : ACursor) (site m : Nat → GExpr) (u v : GExpr) (n S : Nat)
    (hn : s.base.eval env ae = n) (hs : ∀ i, (site i).eval env ae = S + i) :
    cnotCom cfg ae dim env s site m u v =
      Com.useq (quarterCommand dim (cfg.ancBase.eval env ae + S) (cfg.measAnc.eval env ae)
          (cfg.mBase.eval env ae + n) (cfg.mBase.eval env ae + (n + 1))
          (cfg.mBase.eval env ae + (n + 2))
          [⟨cfg.dataOff.eval env ae + u.eval env ae, .z⟩, ⟨cfg.dataOff.eval env ae + v.eval env ae, .x⟩]
          (frameCom ae dim env cfg.ancBase cfg.dataOff [⟨u, .z, .q⟩, ⟨v, .x, .q⟩]))
        (Com.useq (Com.useq (quarterCommand dim (cfg.ancBase.eval env ae + (S + 1))
            (cfg.measAnc.eval env ae) (cfg.mBase.eval env ae + (n + 3))
            (cfg.mBase.eval env ae + (n + 4)) (cfg.mBase.eval env ae + (n + 5))
            [⟨cfg.dataOff.eval env ae + u.eval env ae, .z⟩] (zFrame cfg ae dim env u))
            (zFrame cfg ae dim env u))
          (Com.useq (quarterCommand dim (cfg.ancBase.eval env ae + (S + 2))
            (cfg.measAnc.eval env ae) (cfg.mBase.eval env ae + (n + 6))
            (cfg.mBase.eval env ae + (n + 7)) (cfg.mBase.eval env ae + (n + 8))
            [⟨cfg.dataOff.eval env ae + v.eval env ae, .x⟩] (xFrame cfg ae dim env v))
            (xFrame cfg ae dim env v))) := by
  simp [cnotCom, GenericQuarterCapsule.signedQuarter, GenericQuarterCapsule.quarterCom_eq,
    zFrame, xFrame, NamedQuarterAllocation.after, NamedQuarterAllocation.afterJoint,
    GenericRotationAllocation.afterPrep, FormalRV.Symbolic.NExpr.eval, groundAxis, wireOf, hn, hs,
    Nat.add_assoc]

theorem hP_z' {V : Nat} : hP dim V * pad_u dim V σz * hP dim V = pad_u dim V σx := by
  rw [hP, pad_u_mul_pad_u, pad_u_mul_pad_u, hMatrix_σz_hMatrix']

local notation "aB" => cfg.ancBase.eval env ae
local notation "mB" => cfg.mBase.eval env ae
local notation "MA" => cfg.measAnc.eval env ae
local notation "wU" u => cfg.dataOff.eval env ae + Symbolic.NExpr.eval env ae u

/-- ★ An allocated `CNOT` block is the joint-first `CZ` block conjugated by `H` on the target. -/
theorem hrel_cnot (s : ACursor) (site m : Nat → GExpr) (u v : GExpr) (n S : Nat)
    (hn : s.base.eval env ae = n) (hs : ∀ i, (site i).eval env ae = S + i)
    (hu : cfg.dataOff.eval env ae + u.eval env ae < aB)
    (hv : cfg.dataOff.eval env ae + v.eval env ae < aB)
    (huv : u.eval env ae ≠ v.eval env ae) (hA : aB ≤ mB) (hR : mB + n + 9 ≤ MA) (hM : MA < dim) :
    HRel (cfg.dataOff.eval env ae + v.eval env ae) (cnotCom cfg ae dim env s site m u v)
      (czBlock2 dim MA (cfg.dataOff.eval env ae + u.eval env ae)
        (cfg.dataOff.eval env ae + v.eval env ae)
        (aB + S) (mB + n) (mB + (n + 1)) (mB + (n + 2))
        (aB + (S + 1)) (mB + (n + 3)) (mB + (n + 4)) (mB + (n + 5))
        (aB + (S + 2)) (mB + (n + 6)) (mB + (n + 7)) (mB + (n + 8))
        (zFrame cfg ae dim env u) (zFrame cfg ae dim env v)
        (frameCom ae dim env cfg.ancBase cfg.dataOff [⟨u, .z, .q⟩, ⟨v, .z, .q⟩])) := by
  set U := cfg.dataOff.eval env ae + u.eval env ae with hU
  set V := cfg.dataOff.eval env ae + v.eval env ae with hV
  have hVd : V < dim := by omega
  have hUV : U ≠ V := by omega
  rw [cnotCom_eq cfg ae dim env s site m u v n S hn hs]
  have hF0 : HRel V (frameCom ae dim env cfg.ancBase cfg.dataOff [⟨u, .z, .q⟩, ⟨v, .x, .q⟩])
      (frameCom ae dim env cfg.ancBase cfg.dataOff [⟨u, .z, .q⟩, ⟨v, .z, .q⟩]) := by
    refine hrel_of_conj dim hVd (paulis dim [⟨U, .z⟩, ⟨V, .z⟩]) (paulis dim [⟨U, .z⟩, ⟨V, .x⟩])
      (zxFrame_paulis cfg ae dim env u v) (zzFrame_paulis cfg ae dim env u v) ?_
    simp only [paulis_cons, paulis_nil, FormalRV.QParamSpecPPM.GateDictionary.pauliMatrix,
      Matrix.one_mul]
    rw [← Matrix.mul_assoc, Matrix.mul_assoc (hP dim V * pad_u dim V σz) (pad_u dim U σz),
      show pad_u dim U σz * hP dim V = hP dim V * pad_u dim U σz from
        pad_u_disjoint_comm' dim U V σz hMatrix hUV, ← Matrix.mul_assoc, hP_z' dim]
  have hF2 : HRel V (xFrame cfg ae dim env v) (zFrame cfg ae dim env v) :=
    hrel_of_conj dim hVd (pad_u dim V σz) (pad_u dim V σx) (xFrame_pad cfg ae dim env v)
      (zFrame_pad cfg ae dim env v) (hP_z' dim)
  have fz : ComFresh V (zFrame cfg ae dim env u) := by
    refine fresh_frameCom cfg ae dim env V _ (fun f hf ↦ ?_)
    simp only [List.mem_singleton] at hf; subst hf
    simp only [wireOf, FormalRV.Symbolic.NExpr.eval]; omega
  unfold czBlock2
  refine HRel.useq hVd (hrel_quarter_x2 hVd _ _ _ _ _ U (by omega) (by omega) (by omega)
    (by omega) (by omega) hF0) (HRel.useq hVd (HRel.useq hVd (HRel.fresh hVd _ ?_)
      (HRel.fresh hVd _ fz)) (HRel.useq hVd (hrel_quarter_x1 hVd _ _ _ _ _ (by omega) (by omega)
        (by omega) (by omega) (by omega) hF2) hF2))
  exact fresh_quarterCommand V _ _ _ _ _ _ _ (by simp; omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) fz


/-- The joint-first `CZ` block at the layout's wires is `CZ` and the `czJ` junk. -/
theorem czBlock2_layout (u v : GExpr) (n S : Nat)
    (hu : cfg.dataOff.eval env ae + u.eval env ae < aB)
    (hv : cfg.dataOff.eval env ae + v.eval env ae < aB)
    (huv : u.eval env ae ≠ v.eval env ae)
    (hA : aB + S + 3 ≤ mB) (hR : mB + n + 9 ≤ MA) (hM : MA < dim)
    (σ : DensityMat dim) (hσ : CleanOn dim (MA :: czRecs (mB + n)) σ) :
    c_eval (czBlock2 dim MA (cfg.dataOff.eval env ae + u.eval env ae)
        (cfg.dataOff.eval env ae + v.eval env ae)
        (aB + S) (mB + n) (mB + (n + 1)) (mB + (n + 2))
        (aB + (S + 1)) (mB + (n + 3)) (mB + (n + 4)) (mB + (n + 5))
        (aB + (S + 2)) (mB + (n + 6)) (mB + (n + 7)) (mB + (n + 8))
        (zFrame cfg ae dim env u) (zFrame cfg ae dim env v)
        (frameCom ae dim env cfg.ancBase cfg.dataOff [⟨u, .z, .q⟩, ⟨v, .z, .q⟩])) σ =
      czJ dim (aB + S) (mB + n) (conjBy (czN (cfg.dataOff.eval env ae + u.eval env ae)
          (cfg.dataOff.eval env ae + v.eval env ae)) σ) := by
  have h := czBlock2_channel MA
    (cfg.dataOff.eval env ae + u.eval env ae) (cfg.dataOff.eval env ae + v.eval env ae)
    (aB + S) (mB + n) (mB + (n + 1)) (mB + (n + 2))
    (aB + (S + 1)) (mB + (n + 3)) (mB + (n + 4)) (mB + (n + 5))
    (aB + (S + 2)) (mB + (n + 6)) (mB + (n + 7)) (mB + (n + 8))
    (by omega) (by omega) (by omega)
    (by constructor <;> omega) (by constructor <;> omega) (by constructor <;> omega)
    (by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; omega)
    (by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢; omega)
    (by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢; omega)
    _ _ _ (zFrame_paulis cfg ae dim env u) (zFrame_paulis cfg ae dim env v)
    (zzFrame_paulis cfg ae dim env u v) σ
    (by simpa only [czRecs, Nat.add_assoc] using hσ)
  rw [h]
  simp only [czJ, Function.comp_apply, Nat.add_assoc]

/-- ★ The allocated S-CCX template has the channel of `ccxCom` at its wires. -/
theorem ccxAllocCom_channel (st : ACursor) (m site : Nat → GExpr) (a b c : GExpr) (n S : Nat)
    (hn : st.base.eval env ae = n) (hs : ∀ i, (site i).eval env ae = S + i)
    (qa qb qc x y z : Fin dim)
    (hqa : cfg.dataOff.eval env ae + a.eval env ae = qa)
    (hqb : cfg.dataOff.eval env ae + b.eval env ae = qb)
    (hqc : cfg.dataOff.eval env ae + c.eval env ae = qc)
    (hx : aB + S = x) (hy : aB + (S + 1) = y) (hz : aB + (S + 2) = z) (ρ : DensityMat dim) :
    c_eval (ccxAllocCom cfg st ae dim env m site a b c) ρ =
      c_eval (ccxCom qa qb qc x y z (mB + n) (mB + (n + 1)) (mB + (n + 2)) MA
        (mB + (n + 3)) (mB + (n + 4)) (mB + (n + 5)) (mB + (n + 6)) (mB + (n + 7)) (mB + (n + 8))
        (zFrame cfg ae dim env a) (zFrame cfg ae dim env b) (xFrame cfg ae dim env c)
        (cnotCom cfg ae dim env (cczC cfg st m 6) (fun i ↦ site (3 + i)) (fun i ↦ m (6 + i)) b c)
        (cnotCom cfg ae dim env (cczB1 cfg st m) (fun i ↦ site (6 + i)) (fun i ↦ m (12 + i)) a c)
        (czCom cfg ae dim env (cczB2 cfg st m) (fun i ↦ site (9 + i)) (fun i ↦ m (18 + i)) a b))
        ρ := by
  simp only [ccxAllocCom, ccxCom, resetCom, prepCom, measComX, cczPrepCom,
    FormalRV.QParamPPM.QuarterRotEncapsulation.c_eval_useq_rw]
  simp [cczRec, cczC, afterMeas, afterCcz, groundAxis, wireOf, FormalRV.Symbolic.NExpr.eval, hn,
    hs, ← hqa, ← hqb, ← hqc, ← hx, ← hy, ← hz, Nat.add_assoc]


set_option maxHeartbeats 3200000 in
/-- ★★ **The allocated S-CCX template is `CCX` on its operands, then junk**, on every input
clean on the parity workspace and the template's 36 records. -/
theorem ccx_lowering (st : ACursor) (m site : Nat → GExpr) (a b c : GExpr) (n S : Nat)
    (hn : st.base.eval env ae = n) (hs : ∀ i, (site i).eval env ae = S + i)
    (qa qb qc x y z : Fin dim)
    (hqa : cfg.dataOff.eval env ae + a.eval env ae = qa)
    (hqb : cfg.dataOff.eval env ae + b.eval env ae = qb)
    (hqc : cfg.dataOff.eval env ae + c.eval env ae = qc)
    (hx : aB + S = x) (hy : aB + (S + 1) = y) (hz : aB + (S + 2) = z)
    (hda : (qa : Nat) < aB) (hdb : (qb : Nat) < aB) (hdc : (qc : Nat) < aB)
    (hab : qa ≠ qb) (hac : qa ≠ qc) (hbc : qb ≠ qc)
    (hA : aB + S + 12 ≤ mB) (hR : mB + n + 36 ≤ MA) (hM : MA < dim)
    (ρ : DensityMat dim) (hρ : CleanOn dim (pool MA (mB + n) (mB + n + 36)) ρ) :
    c_eval (ccxAllocCom cfg st ae dim env m site a b c) ρ =
      ccxJunk qc x y z (mB + n) (mB + (n + 1)) (mB + (n + 2)) (mB + (n + 3)) (mB + (n + 4))
        (mB + (n + 5)) (mB + (n + 6)) (mB + (n + 7)) (mB + (n + 8))
        (czJ dim (aB + (S + 3)) (mB + (n + 9))) (czJ dim (aB + (S + 6)) (mB + (n + 18)))
        (czJ dim (aB + (S + 9)) (mB + (n + 27))) (conjBy (ccxP qa qb qc) ρ) := by
  have nab : (qa : Nat) ≠ qb := fun e ↦ hab (Fin.ext e)
  have nac : (qa : Nat) ≠ qc := fun e ↦ hac (Fin.ext e)
  have nbc : (qb : Nat) ≠ qc := fun e ↦ hbc (Fin.ext e)
  have c6 := cczC6_base cfg ae env st m n hn
  have c15 := czAfter_base cfg ae env _ (fun i ↦ m (6 + i)) _ c6
  have c24 := czAfter_base cfg ae env _ (fun i ↦ m (12 + i)) _ c15
  have fz : ∀ w : GExpr, cfg.dataOff.eval env ae + w.eval env ae ≠ qc →
      ComFresh (qc : Nat) (zFrame cfg ae dim env w) := fun w hw ↦ by
    refine fresh_frameCom cfg ae dim env _ _ (fun f hf ↦ ?_)
    simp only [List.mem_singleton] at hf; subst hf
    simpa only [wireOf, FormalRV.Symbolic.NExpr.eval] using hw
  rw [ccxAllocCom_channel cfg ae dim env st m site a b c n S hn hs qa qb qc x y z hqa hqb hqc
    hx hy hz]
  refine ccx_channel qa qb qc x y z _ _ _ _ _ _ _ _ _ _ _ _ _ (zFrame cfg ae dim env c) _
    (czBlock2 dim MA (cfg.dataOff.eval env ae + b.eval env ae)
      (cfg.dataOff.eval env ae + c.eval env ae)
      (aB + (S + 3)) (mB + (n + 9)) (mB + (n + 9 + 1)) (mB + (n + 9 + 2))
      (aB + (S + 3 + 1)) (mB + (n + 9 + 3)) (mB + (n + 9 + 4)) (mB + (n + 9 + 5))
      (aB + (S + 3 + 2)) (mB + (n + 9 + 6)) (mB + (n + 9 + 7)) (mB + (n + 9 + 8))
      (zFrame cfg ae dim env b) (zFrame cfg ae dim env c)
      (frameCom ae dim env cfg.ancBase cfg.dataOff [⟨b, .z, .q⟩, ⟨c, .z, .q⟩]))
    _
    (czBlock2 dim MA (cfg.dataOff.eval env ae + a.eval env ae)
      (cfg.dataOff.eval env ae + c.eval env ae)
      (aB + (S + 6)) (mB + (n + 18)) (mB + (n + 18 + 1)) (mB + (n + 18 + 2))
      (aB + (S + 6 + 1)) (mB + (n + 18 + 3)) (mB + (n + 18 + 4)) (mB + (n + 18 + 5))
      (aB + (S + 6 + 2)) (mB + (n + 18 + 6)) (mB + (n + 18 + 7)) (mB + (n + 18 + 8))
      (zFrame cfg ae dim env a) (zFrame cfg ae dim env c)
      (frameCom ae dim env cfg.ancBase cfg.dataOff [⟨a, .z, .q⟩, ⟨c, .z, .q⟩]))
    _ _ _ _
    (czRecs (mB + (n + 9))) (czRecs (mB + (n + 18))) (czRecs (mB + (n + 27)))
    (czTouched (aB + (S + 3)) (mB + (n + 9))) (czTouched (aB + (S + 6)) (mB + (n + 18)))
    (czTouched (aB + (S + 9)) (mB + (n + 27)))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ρ ?_
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true,
      List.nodup_nil, and_true, Fin.ext_iff]
    omega
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true,
      List.nodup_nil, and_true]
    omega
  · intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; omega
  · intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢; omega
  · intro w hw
    simp only [czRecs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw; omega
  · intro w hw
    simp only [czRecs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢; omega
  · intro w hw
    simp only [czTouched, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
    omega
  · intro w hw
    simp only [czRecs, czTouched, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hw ⊢
    omega
  · intro w hw
    simp only [czRecs, czTouched, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hw ⊢
    omega
  · intro σ; rw [zFrame_pad, hqa]
  · intro σ; rw [zFrame_pad, hqb]
  · intro σ; rw [zFrame_pad, hqc]
  · intro σ hσ
    have h := czBlock2_layout cfg ae dim env b c (n + 9) (S + 3) (by omega) (by omega)
      (by omega) (by omega) (by omega) hM σ (by simpa only [Nat.add_assoc] using hσ)
    simp only [Nat.add_assoc] at h ⊢
    rw [h, hqb, hqc]
  · intro σ hσ
    have h := czBlock2_layout cfg ae dim env a c (n + 18) (S + 6) (by omega) (by omega)
      (by omega) (by omega) (by omega) hM σ (by simpa only [Nat.add_assoc] using hσ)
    simp only [Nat.add_assoc] at h ⊢
    rw [h, hqa, hqc]
  · intro σ hσ
    have h := czCom_channel cfg ae dim env (cczB2 cfg st m) (fun i ↦ site (9 + i))
      (fun i ↦ m (18 + i)) a b (n + 27) (S + 9) c24 (fun i ↦ by rw [hs]; omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) hM σ
      (by simpa only [Nat.add_assoc] using hσ)
    rw [h, hqa, hqb]
  · exact localJ_czJ dim _ _
  · exact localJ_czJ dim _ _
  · exact localJ_czJ dim _ _
  · exact fz a (by omega)
  · exact fz b (by omega)
  · rw [czCom_eq cfg ae dim env (cczB2 cfg st m) (fun i ↦ site (9 + i)) (fun i ↦ m (18 + i)) a b
      (n + 27) (S + 9) c24 (fun i ↦ by rw [hs]; omega)]
    have fzz : ComFresh (qc : Nat)
        (frameCom ae dim env cfg.ancBase cfg.dataOff [⟨a, .z, .q⟩, ⟨b, .z, .q⟩]) := by
      refine fresh_frameCom cfg ae dim env _ _ (fun f hf ↦ ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> simp only [wireOf, FormalRV.Symbolic.NExpr.eval] <;> omega
    refine ⟨⟨fresh_quarterCommand _ _ _ _ _ _ _ _ (by simp; omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (fz a (by omega)), fz a (by omega)⟩,
      ⟨fresh_quarterCommand _ _ _ _ _ _ _ _ (by simp; omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (fz b (by omega)), fz b (by omega)⟩,
      fresh_quarterCommand _ _ _ _ _ _ _ _ (by simp; omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) fzz⟩
  · rw [← hqc]
    exact hrel_of_conj dim (by omega) _ _ (xFrame_pad cfg ae dim env c)
      (zFrame_pad cfg ae dim env c) (hP_z' dim)
  · have h := hrel_cnot cfg ae dim env (cczC cfg st m 6) (fun i ↦ site (3 + i))
      (fun i ↦ m (6 + i)) b c (n + 9) (S + 3) c6 (fun i ↦ by rw [hs]; omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) hM
    rw [← hqc]
    simpa only [Nat.add_assoc] using h
  · have h := hrel_cnot cfg ae dim env (cczB1 cfg st m) (fun i ↦ site (6 + i))
      (fun i ↦ m (12 + i)) a c (n + 18) (S + 6) c15 (fun i ↦ by rw [hs]; omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) hM
    rw [← hqc]
    simpa only [Nat.add_assoc] using h
  · refine cleanOn_mono (fun w hw ↦ ?_) hρ
    rw [mem_pool]
    simp only [czRecs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    omega

end

end FormalRV.Descent.Passes
