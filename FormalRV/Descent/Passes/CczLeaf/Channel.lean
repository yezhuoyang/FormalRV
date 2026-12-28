import FormalRV.Descent.Passes.CczLeaf.Alloc
import FormalRV.QParamPPM.CczTeleport.Invis
import FormalRV.QParamPPM.CczTeleport.Ideal

/-!
# The `|CCZ>` template at one parameter point: its channel

The allocated command `cczAllocCom` has the channel of the template command `CczTeleport.cczCom` at
the layout's wires (`cczAllocCom_channel`): a `CCZ` on its operands, then junk (`ccz_lowering`). -/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ScopedCalls FormalRV.QParamPPM.ToCirc
open FormalRV.QParamSpecPPM
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpecPPM.ContextualAllocation (Placement AllocatedAs)
open FormalRV.QParamPPM.PauliBasisPin (groundAxis measurementCom)
open FormalRV.QParamSpecPPM.FrameDictionary (frameCom frameCom_channel)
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

/-- One `CZ` block's allocated command is the committed `czBlock` at its wires. -/
theorem czCom_eq (s : ACursor) (site m : Nat → GExpr) (u v : GExpr) (n S : Nat)
    (hn : s.base.eval env ae = n) (hs : ∀ i, (site i).eval env ae = S + i) :
    czCom cfg ae dim env s site m u v =
      czBlock dim (cfg.measAnc.eval env ae)
        (cfg.dataOff.eval env ae + u.eval env ae) (cfg.dataOff.eval env ae + v.eval env ae)
        (cfg.ancBase.eval env ae + S) (cfg.mBase.eval env ae + n)
        (cfg.mBase.eval env ae + (n + 1)) (cfg.mBase.eval env ae + (n + 2))
        (cfg.ancBase.eval env ae + (S + 1)) (cfg.mBase.eval env ae + (n + 3))
        (cfg.mBase.eval env ae + (n + 4)) (cfg.mBase.eval env ae + (n + 5))
        (cfg.ancBase.eval env ae + (S + 2)) (cfg.mBase.eval env ae + (n + 6))
        (cfg.mBase.eval env ae + (n + 7)) (cfg.mBase.eval env ae + (n + 8))
        (zFrame cfg ae dim env u) (zFrame cfg ae dim env v)
        (frameCom ae dim env cfg.ancBase cfg.dataOff [⟨u, .z, .q⟩, ⟨v, .z, .q⟩]) := by
  simp [czCom, GenericQuarterCapsule.signedQuarter, GenericQuarterCapsule.quarterCom_eq, czBlock,
    zFrame, NamedQuarterAllocation.after, NamedQuarterAllocation.afterJoint,
    GenericRotationAllocation.afterPrep, FormalRV.Symbolic.NExpr.eval, groundAxis, wireOf, hn, hs,
    Nat.add_assoc]

/-- The allocated template has the channel of the committed template command at its wires. -/
theorem cczAllocCom_channel (st : ACursor) (m site : Nat → GExpr) (a b c : GExpr) (n S : Nat)
    (hn : st.base.eval env ae = n) (hs : ∀ i, (site i).eval env ae = S + i)
    (qa qb qc x y z : Fin dim)
    (hqa : cfg.dataOff.eval env ae + a.eval env ae = qa)
    (hqb : cfg.dataOff.eval env ae + b.eval env ae = qb)
    (hqc : cfg.dataOff.eval env ae + c.eval env ae = qc)
    (hx : cfg.ancBase.eval env ae + S = x) (hy : cfg.ancBase.eval env ae + (S + 1) = y)
    (hz : cfg.ancBase.eval env ae + (S + 2) = z) (ρ : DensityMat dim) :
    c_eval (cczAllocCom cfg st ae dim env m site a b c) ρ =
      c_eval (cczCom qa qb qc x y z (cfg.mBase.eval env ae + n) (cfg.mBase.eval env ae + (n + 1))
        (cfg.mBase.eval env ae + (n + 2)) (cfg.measAnc.eval env ae)
        (cfg.mBase.eval env ae + (n + 3)) (cfg.mBase.eval env ae + (n + 4))
        (cfg.mBase.eval env ae + (n + 5)) (cfg.mBase.eval env ae + (n + 6))
        (cfg.mBase.eval env ae + (n + 7)) (cfg.mBase.eval env ae + (n + 8))
        (zFrame cfg ae dim env a) (zFrame cfg ae dim env b) (zFrame cfg ae dim env c)
        (czCom cfg ae dim env (cczC cfg st m 6) (fun i ↦ site (3 + i)) (fun i ↦ m (6 + i)) b c)
        (czCom cfg ae dim env (cczB1 cfg st m) (fun i ↦ site (6 + i)) (fun i ↦ m (12 + i)) a c)
        (czCom cfg ae dim env (cczB2 cfg st m) (fun i ↦ site (9 + i)) (fun i ↦ m (18 + i)) a b))
        ρ := by
  simp only [cczAllocCom, cczCom, resetCom, prepCom, measCom, cczPrepCom,
    FormalRV.Framework.BaseCom.c_eval_useq]
  simp [cczRec, cczC, afterMeas, afterCcz, groundAxis, wireOf, FormalRV.Symbolic.NExpr.eval, hn,
    hs, ← hqa, ← hqb, ← hqc, ← hx, ← hy, ← hz, Nat.add_assoc]

theorem zFrame_paulis (x : GExpr) (ρ : DensityMat dim) :
    c_eval (zFrame cfg ae dim env x) ρ =
      conjBy (paulis dim [⟨cfg.dataOff.eval env ae + x.eval env ae, .z⟩]) ρ := by
  rw [zFrame, frameCom_channel, ← GenericQuarterCapsule.paulis_ground]
  simp [groundAxis, wireOf, FormalRV.Symbolic.NExpr.eval, conjBy]

theorem zFrame_pad (x : GExpr) (ρ : DensityMat dim) :
    c_eval (zFrame cfg ae dim env x) ρ =
      conjBy (pad_u dim (cfg.dataOff.eval env ae + x.eval env ae) σz) ρ := by
  rw [zFrame_paulis]
  simp [paulis_cons, FormalRV.QParamSpecPPM.GateDictionary.pauliMatrix]

theorem zzFrame_paulis (u v : GExpr) (ρ : DensityMat dim) :
    c_eval (frameCom ae dim env cfg.ancBase cfg.dataOff [⟨u, .z, .q⟩, ⟨v, .z, .q⟩]) ρ =
      conjBy (paulis dim [⟨cfg.dataOff.eval env ae + u.eval env ae, .z⟩,
        ⟨cfg.dataOff.eval env ae + v.eval env ae, .z⟩]) ρ := by
  rw [frameCom_channel, ← GenericQuarterCapsule.paulis_ground]
  simp [groundAxis, wireOf, FormalRV.Symbolic.NExpr.eval, conjBy]

/-- The junk of one `CZ` block: its three gadgets', sites from `A`, records from `r`. -/
noncomputable def czJ (dim A r : Nat) : DensityMat dim → DensityMat dim :=
  (qrJunk dim (A + 2) (r + 6) (r + 7) (r + 8) ∘ qrJunk dim (A + 1) (r + 3) (r + 4) (r + 5)) ∘
    qrJunk dim A r (r + 1) (r + 2)

/-- The nine records of one `CZ` block. -/
def czRecs (r : Nat) : List Nat := [r, r + 1, r + 2, r + 3, r + 4, r + 5, r + 6, r + 7, r + 8]

/-- The twelve wires one `CZ` block's junk acts on. -/
def czTouched (A r : Nat) : List Nat :=
  [A, r, r + 1, r + 2] ++ ([A + 1, r + 3, r + 4, r + 5] ++ [A + 2, r + 6, r + 7, r + 8])

theorem localJ_czJ (A r : Nat) : LocalJ (dim := dim) (czTouched A r) (czJ dim A r) :=
  (localJ_qrJunk A r (r + 1) (r + 2)).comp
    ((localJ_qrJunk (A + 1) (r + 3) (r + 4) (r + 5)).comp
      (localJ_qrJunk (A + 2) (r + 6) (r + 7) (r + 8)))

/-- **One allocated `CZ` block is `CZ` and its junk**, on inputs clean on the parity
workspace and its nine records. -/
theorem czCom_channel (s : ACursor) (site m : Nat → GExpr) (u v : GExpr) (n S : Nat)
    (hn : s.base.eval env ae = n) (hs : ∀ i, (site i).eval env ae = S + i)
    (hu : cfg.dataOff.eval env ae + u.eval env ae < cfg.ancBase.eval env ae)
    (hv : cfg.dataOff.eval env ae + v.eval env ae < cfg.ancBase.eval env ae)
    (huv : u.eval env ae ≠ v.eval env ae)
    (hA : cfg.ancBase.eval env ae + S + 3 ≤ cfg.mBase.eval env ae)
    (hR : cfg.mBase.eval env ae + n + 9 ≤ cfg.measAnc.eval env ae)
    (hM : cfg.measAnc.eval env ae < dim)
    (σ : DensityMat dim)
    (hσ : CleanOn dim (cfg.measAnc.eval env ae :: czRecs (cfg.mBase.eval env ae + n)) σ) :
    c_eval (czCom cfg ae dim env s site m u v) σ =
      czJ dim (cfg.ancBase.eval env ae + S) (cfg.mBase.eval env ae + n)
        (conjBy (czN (cfg.dataOff.eval env ae + u.eval env ae)
          (cfg.dataOff.eval env ae + v.eval env ae)) σ) := by
  rw [czCom_eq cfg ae dim env s site m u v n S hn hs]
  have h := czBlock_channel (cfg.measAnc.eval env ae)
    (cfg.dataOff.eval env ae + u.eval env ae) (cfg.dataOff.eval env ae + v.eval env ae)
    (cfg.ancBase.eval env ae + S) (cfg.mBase.eval env ae + n)
    (cfg.mBase.eval env ae + (n + 1)) (cfg.mBase.eval env ae + (n + 2))
    (cfg.ancBase.eval env ae + (S + 1)) (cfg.mBase.eval env ae + (n + 3))
    (cfg.mBase.eval env ae + (n + 4)) (cfg.mBase.eval env ae + (n + 5))
    (cfg.ancBase.eval env ae + (S + 2)) (cfg.mBase.eval env ae + (n + 6))
    (cfg.mBase.eval env ae + (n + 7)) (cfg.mBase.eval env ae + (n + 8))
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

local notation "aB" => cfg.ancBase.eval env ae
local notation "mB" => cfg.mBase.eval env ae
local notation "MA" => cfg.measAnc.eval env ae

theorem cczC6_base (st : ACursor) (m : Nat → GExpr) (n : Nat) (hn : st.base.eval env ae = n) :
    (cczC cfg st m 6).base.eval env ae = n + 9 := by
  simp [cczC, afterMeas, afterCcz, FormalRV.Symbolic.NExpr.eval, hn, Nat.add_assoc]

theorem czAfter_base (s : ACursor) (m : Nat → GExpr) (n : Nat) (hn : s.base.eval env ae = n) :
    (czAfter cfg s m).base.eval env ae = n + 9 := by
  simp [czAfter, NamedQuarterAllocation.after, NamedQuarterAllocation.afterJoint,
    GenericRotationAllocation.afterPrep, FormalRV.Symbolic.NExpr.eval, hn, Nat.add_assoc]

theorem cczAfter_base (st : ACursor) (m : Nat → GExpr) (n : Nat) (hn : st.base.eval env ae = n) :
    (cczAfter cfg st m).base.eval env ae = n + 36 := by
  have h1 := czAfter_base cfg ae env _ (fun i ↦ m (6 + i)) _ (cczC6_base cfg ae env st m n hn)
  have h2 := czAfter_base cfg ae env _ (fun i ↦ m (12 + i)) _ h1
  have h3 := czAfter_base cfg ae env _ (fun i ↦ m (18 + i)) _ h2
  simpa only [Nat.add_assoc] using! h3

set_option maxHeartbeats 1600000 in
/-- **The allocated `|CCZ>` template is `CCZ` on its operands, then junk**, on every input
clean on the parity workspace and the template's 36 records. -/
theorem ccz_lowering (st : ACursor) (m site : Nat → GExpr) (a b c : GExpr) (n S : Nat)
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
    c_eval (cczAllocCom cfg st ae dim env m site a b c) ρ =
      cczJunk x y z (mB + n) (mB + (n + 1)) (mB + (n + 2)) (mB + (n + 3)) (mB + (n + 4))
        (mB + (n + 5)) (mB + (n + 6)) (mB + (n + 7)) (mB + (n + 8))
        (czJ dim (aB + (S + 3)) (mB + (n + 9))) (czJ dim (aB + (S + 6)) (mB + (n + 18)))
        (czJ dim (aB + (S + 9)) (mB + (n + 27))) (conjBy (cczP qa qb qc) ρ) := by
  have nab : (qa : Nat) ≠ qb := fun e ↦ hab (Fin.ext e)
  have nac : (qa : Nat) ≠ qc := fun e ↦ hac (Fin.ext e)
  have nbc : (qb : Nat) ≠ qc := fun e ↦ hbc (Fin.ext e)
  have c6 := cczC6_base cfg ae env st m n hn
  have c15 := czAfter_base cfg ae env _ (fun i ↦ m (6 + i)) _ c6
  have c24 := czAfter_base cfg ae env _ (fun i ↦ m (12 + i)) _ c15
  rw [cczAllocCom_channel cfg ae dim env st m site a b c n S hn hs qa qb qc x y z hqa hqb hqc
    hx hy hz]
  refine ccz_channel qa qb qc x y z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (czRecs (mB + (n + 9))) (czRecs (mB + (n + 18))) (czRecs (mB + (n + 27)))
    (czTouched (aB + (S + 3)) (mB + (n + 9))) (czTouched (aB + (S + 6)) (mB + (n + 18)))
    (czTouched (aB + (S + 9)) (mB + (n + 27)))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ρ ?_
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
    have h := czCom_channel cfg ae dim env (cczC cfg st m 6) (fun i ↦ site (3 + i))
      (fun i ↦ m (6 + i)) b c (n + 9) (S + 3) c6 (fun i ↦ by rw [hs]; omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) hM σ
      (by simpa only [Nat.add_assoc] using hσ)
    rw [h, hqb, hqc]
  · intro σ hσ
    have h := czCom_channel cfg ae dim env (cczB1 cfg st m) (fun i ↦ site (6 + i))
      (fun i ↦ m (12 + i)) a c (n + 18) (S + 6) c15 (fun i ↦ by rw [hs]; omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) hM σ
      (by simpa only [Nat.add_assoc] using hσ)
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
  · refine cleanOn_mono (fun w hw ↦ ?_) hρ
    rw [mem_pool]
    simp only [czRecs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    omega

end

end FormalRV.Descent.Passes
