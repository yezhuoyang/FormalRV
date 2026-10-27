import FormalRV.Descent.Passes.CczLeaf.AccxAlloc
import FormalRV.Descent.Passes.CczLeaf.CcxChannel
import FormalRV.QParamPPM.CczTeleport.Auto.AutoCcxCapsule

/-!
# The S-ACCX template at one parameter point: its channel

The allocated routing pair is the capsule's `pairCom` at its wires (`accxPairCom_eq`, an equality
of commands); the allocated preparation is the capsule's reset followed by `autoPrepCom`
(`autoPrepComA_channel`); so the allocated template has the channel of `autoComX` at the layout's
wires (`accxAllocCom_channel`), and by `auto_ccx_channel` it is `CCX` on its operands followed by
junk (`accx_lowering`).

Wires at a cursor base `n` and site base `S`: sites `aB + S + i` (`x y z p1 q1 p2 q2 p3 q3`);
records `mB + n + 0 … 8` (resets), `mB + n + 9 … 14` (`m₁ m₂ m₃ s₁ s₂ s₃`), and per routing pair
`(z1, z2, x1, x2)` = `mB + n + 15 … 18`, `19 … 22`, `23 … 26`.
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

/-! ## Wire bookkeeping, in small contexts -/

/-- A record of `auto_ccx_channel`'s 28-record list at the layout is the workspace or one of the
27 template records. -/
theorem accx_recs_mem {B n M w : Nat}
    (hw : w ∈ [B + n, B + (n + 1), B + (n + 2), B + (n + 3), B + (n + 4), B + (n + 5),
      B + (n + 6), B + (n + 7), B + (n + 8), M, B + (n + 9), B + (n + 10), B + (n + 11),
      B + (n + 12), B + (n + 13), B + (n + 14), B + (n + 15), B + (n + 16), B + (n + 17),
      B + (n + 18), B + (n + 19), B + (n + 20), B + (n + 21), B + (n + 22), B + (n + 23),
      B + (n + 24), B + (n + 25), B + (n + 26)]) :
    w = M ∨ (B + n ≤ w ∧ w < B + n + 27) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  omega

theorem accx_recs_nodup (B n M : Nat) (hM : B + n + 27 ≤ M) :
    [B + n, B + (n + 1), B + (n + 2), B + (n + 3), B + (n + 4), B + (n + 5),
      B + (n + 6), B + (n + 7), B + (n + 8), M, B + (n + 9), B + (n + 10), B + (n + 11),
      B + (n + 12), B + (n + 13), B + (n + 14), B + (n + 15), B + (n + 16), B + (n + 17),
      B + (n + 18), B + (n + 19), B + (n + 20), B + (n + 21), B + (n + 22), B + (n + 23),
      B + (n + 24), B + (n + 25), B + (n + 26)].Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true]
  repeat' apply And.intro
  all_goals omega

/-- The 27 template records (the junk's list, without the workspace). -/
theorem accx_recs27_mem {B n w : Nat}
    (hw : w ∈ [B + n, B + (n + 1), B + (n + 2), B + (n + 3), B + (n + 4), B + (n + 5),
      B + (n + 6), B + (n + 7), B + (n + 8), B + (n + 9), B + (n + 10), B + (n + 11),
      B + (n + 12), B + (n + 13), B + (n + 14), B + (n + 15), B + (n + 16), B + (n + 17),
      B + (n + 18), B + (n + 19), B + (n + 20), B + (n + 21), B + (n + 22), B + (n + 23),
      B + (n + 24), B + (n + 25), B + (n + 26)]) :
    B + n ≤ w ∧ w < B + n + 27 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  omega

theorem accx_recs27_nodup (B n : Nat) :
    [B + n, B + (n + 1), B + (n + 2), B + (n + 3), B + (n + 4), B + (n + 5),
      B + (n + 6), B + (n + 7), B + (n + 8), B + (n + 9), B + (n + 10), B + (n + 11),
      B + (n + 12), B + (n + 13), B + (n + 14), B + (n + 15), B + (n + 16), B + (n + 17),
      B + (n + 18), B + (n + 19), B + (n + 20), B + (n + 21), B + (n + 22), B + (n + 23),
      B + (n + 24), B + (n + 25), B + (n + 26)].Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true]
  repeat' apply And.intro
  all_goals omega

/-- Three data wires below the sites and the nine sites, as distinct naturals. -/
theorem accx_nat_nodup12 (a b c A S : Nat) (ha : a < A) (hb : b < A) (hc : c < A)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    [a, b, c, A + S, A + (S + 1), A + (S + 2), A + (S + 3), A + (S + 4), A + (S + 5),
      A + (S + 6), A + (S + 7), A + (S + 8)].Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true]
  repeat' apply And.intro
  all_goals omega

/-- The nine sites as distinct naturals. -/
theorem accx_nat_nodup9 (A S : Nat) :
    [A + S, A + (S + 1), A + (S + 2), A + (S + 3), A + (S + 4), A + (S + 5), A + (S + 6),
      A + (S + 7), A + (S + 8)].Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true]
  repeat' apply And.intro
  all_goals omega

/-- The data and the nine sites as distinct wires. -/
theorem accx_hD {dim : Nat} {qa qb qc x y z p1 q1 p2 q2 p3 q3 : Fin dim} (A S : Nat)
    (hx : A + S = x) (hy : A + (S + 1) = y) (hz : A + (S + 2) = z) (hp1 : A + (S + 3) = p1)
    (hq1 : A + (S + 4) = q1) (hp2 : A + (S + 5) = p2) (hq2 : A + (S + 6) = q2)
    (hp3 : A + (S + 7) = p3) (hq3 : A + (S + 8) = q3)
    (hda : (qa : Nat) < A) (hdb : (qb : Nat) < A) (hdc : (qc : Nat) < A)
    (hab : (qa : Nat) ≠ qb) (hac : (qa : Nat) ≠ qc) (hbc : (qb : Nat) ≠ qc) :
    [qa, qb, qc, x, y, z, p1, q1, p2, q2, p3, q3].Nodup := by
  refine List.Nodup.of_map Fin.val ?_
  simp only [List.map_cons, List.map_nil, ← hx, ← hy, ← hz, ← hp1, ← hq1, ← hp2, ← hq2, ← hp3,
    ← hq3]
  exact accx_nat_nodup12 _ _ _ A S hda hdb hdc hab hac hbc

/-- The nine sites as distinct wires. -/
theorem accx_sites_nodup {dim : Nat} {x y z p1 q1 p2 q2 p3 q3 : Fin dim} (A S : Nat)
    (hx : A + S = x) (hy : A + (S + 1) = y) (hz : A + (S + 2) = z) (hp1 : A + (S + 3) = p1)
    (hq1 : A + (S + 4) = q1) (hp2 : A + (S + 5) = p2) (hq2 : A + (S + 6) = q2)
    (hp3 : A + (S + 7) = p3) (hq3 : A + (S + 8) = q3) :
    [x, y, z, p1, q1, p2, q2, p3, q3].Nodup := by
  refine List.Nodup.of_map Fin.val ?_
  simp only [List.map_cons, List.map_nil, ← hx, ← hy, ← hz, ← hp1, ← hq1, ← hp2, ← hq2, ← hp3,
    ← hq3]
  exact accx_nat_nodup9 A S

/-- The data and the nine sites lie below the record base. -/
theorem accx_data_lt {dim : Nat} {qa qb qc x y z p1 q1 p2 q2 p3 q3 : Fin dim} (A S B : Nat)
    (hx : A + S = x) (hy : A + (S + 1) = y) (hz : A + (S + 2) = z) (hp1 : A + (S + 3) = p1)
    (hq1 : A + (S + 4) = q1) (hp2 : A + (S + 5) = p2) (hq2 : A + (S + 6) = q2)
    (hp3 : A + (S + 7) = p3) (hq3 : A + (S + 8) = q3)
    (hda : (qa : Nat) < A) (hdb : (qb : Nat) < A) (hdc : (qc : Nat) < A) (hB : A + S + 9 ≤ B) :
    ∀ w ∈ [(qa : Nat), qb, qc, x, y, z, p1, q1, p2, q2, p3, q3], w < B := by
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  omega

section

variable (cfg : Placement) (ae : ArrEnv) (dim : Nat) (env : VarEnv)

local notation "aB" => cfg.ancBase.eval env ae
local notation "mB" => cfg.mBase.eval env ae
local notation "MA" => cfg.measAnc.eval env ae

theorem accxC6_base (st : ACursor) (m : Nat → GExpr) (n : Nat) (hn : st.base.eval env ae = n) :
    (accxC cfg st m 6).base.eval env ae = n + 15 := by
  simp [accxC, afterMeas, afterAuto, FormalRV.Symbolic.NExpr.eval, hn, Nat.add_assoc]

theorem accxPairAfter_base (s : ACursor) (m : Nat → GExpr) (r n : Nat)
    (hn : s.base.eval env ae = n) : (accxPairAfter cfg m s r).base.eval env ae = n + 4 := by
  simp [accxPairAfter, accxX1, accxZ, accxZ1, afterMeas, FormalRV.Symbolic.NExpr.eval, hn,
    Nat.add_assoc]

theorem accxAfter_base (st : ACursor) (m : Nat → GExpr) (n : Nat)
    (hn : st.base.eval env ae = n) : (accxAfter cfg st m).base.eval env ae = n + 27 := by
  have h1 := accxPairAfter_base cfg ae env _ m 6 _ (accxC6_base cfg ae env st m n hn)
  have h2 := accxPairAfter_base cfg ae env _ m 10 _ h1
  have h3 := accxPairAfter_base cfg ae env _ m 14 _ h2
  rw [accxAfter, accxP2, accxP1]
  omega

/-- ★ **One allocated routing pair is the capsule's `pairCom` at its wires** (an equality of
commands): records `mB + n' … mB + n' + 3` in allocation order `z1, z2, x1, x2`. -/
theorem accxPairCom_eq (m : Nat → GExpr) (s : ACursor) (r : Nat) (cw puw pvw k1 k2 : GExpr)
    (u v : PFactorS) (n' : Nat) (p q : Fin dim) (hn : s.base.eval env ae = n')
    (hp : aB + k1.eval env ae = p) (hq : aB + k2.eval env ae = q) :
    accxPairCom cfg ae dim env m s r cw puw pvw k1 k2 u v =
      pairCom MA (cw.eval env ae) p q (mB + n') (mB + (n' + 1)) (mB + (n' + 2)) (mB + (n' + 3))
        (puw.eval env ae) (pvw.eval env ae)
        (frameCom ae dim env cfg.ancBase cfg.dataOff [u])
        (frameCom ae dim env cfg.ancBase cfg.dataOff [v]) := by
  simp [accxPairCom, accxZBlock, accxXBlock, pairCom, zBlock, xBlock, accxZ1, accxZ, accxX1,
    afterMeas, groundAxis, wireOf, FormalRV.Symbolic.NExpr.eval, hn, ← hp, ← hq, Nat.add_assoc]

/-- ★ **The allocated `|AutoCCZ>` preparation is the capsule's reset, then its gates.** -/
theorem autoPrepComA_channel (st : ACursor) (site : GExpr) (n S : Nat)
    (hn : st.base.eval env ae = n) (hs : site.eval env ae = S)
    (x y z p1 q1 p2 q2 p3 q3 : Fin dim)
    (hx : aB + S = x) (hy : aB + (S + 1) = y) (hz : aB + (S + 2) = z) (hp1 : aB + (S + 3) = p1)
    (hq1 : aB + (S + 4) = q1) (hp2 : aB + (S + 5) = p2) (hq2 : aB + (S + 6) = q2)
    (hp3 : aB + (S + 7) = p3) (hq3 : aB + (S + 8) = q3) (ρ : DensityMat dim) :
    c_eval (autoPrepComA cfg st ae dim env site) ρ =
      c_eval (autoPrepCom x y z p1 q1 p2 q2 p3 q3)
        (c_eval (autoResetCom x y z p1 q1 p2 q2 p3 q3 (mB + n) (mB + (n + 1)) (mB + (n + 2))
          (mB + (n + 3)) (mB + (n + 4)) (mB + (n + 5)) (mB + (n + 6)) (mB + (n + 7))
          (mB + (n + 8))) ρ) := by
  simp only [autoPrepComA, autoPrepCom, autoResetCom, resetCom, prepCom, pairGates,
    FormalRV.QParamPPM.QuarterRotEncapsulation.c_eval_useq_rw]
  simp [hn, hs, ← hx, ← hy, ← hz, ← hp1, ← hq1, ← hp2, ← hq2, ← hp3, ← hq3]

set_option maxHeartbeats 1600000 in
/-- ★ **The allocated S-ACCX template has the channel of `autoComX` at its wires**, the frames
being the allocated `Z`/`X` frames. -/
theorem accxAllocCom_channel (st : ACursor) (m site : Nat → GExpr) (a b c : GExpr) (n S : Nat)
    (hn : st.base.eval env ae = n) (hs : ∀ i, (site i).eval env ae = S + i)
    (qa qb qc x y z p1 q1 p2 q2 p3 q3 : Fin dim)
    (hqa : cfg.dataOff.eval env ae + a.eval env ae = qa)
    (hqb : cfg.dataOff.eval env ae + b.eval env ae = qb)
    (hqc : cfg.dataOff.eval env ae + c.eval env ae = qc)
    (hx : aB + S = x) (hy : aB + (S + 1) = y) (hz : aB + (S + 2) = z) (hp1 : aB + (S + 3) = p1)
    (hq1 : aB + (S + 4) = q1) (hp2 : aB + (S + 5) = p2) (hq2 : aB + (S + 6) = q2)
    (hp3 : aB + (S + 7) = p3) (hq3 : aB + (S + 8) = q3) (ρ : DensityMat dim) :
    c_eval (accxAllocCom cfg st ae dim env m site a b c) ρ =
      c_eval (autoComX qa qb qc x y z p1 q1 p2 q2 p3 q3
        (mB + n) (mB + (n + 1)) (mB + (n + 2)) (mB + (n + 3)) (mB + (n + 4)) (mB + (n + 5))
        (mB + (n + 6)) (mB + (n + 7)) (mB + (n + 8)) MA (mB + (n + 9)) (mB + (n + 10))
        (mB + (n + 11)) (mB + (n + 12)) (mB + (n + 13)) (mB + (n + 14)) (mB + (n + 15))
        (mB + (n + 16)) (mB + (n + 17)) (mB + (n + 18)) (mB + (n + 19)) (mB + (n + 20))
        (mB + (n + 21)) (mB + (n + 22)) (mB + (n + 23)) (mB + (n + 24)) (mB + (n + 25))
        (mB + (n + 26))
        (zFrame cfg ae dim env a) (zFrame cfg ae dim env b) (xFrame cfg ae dim env c)) ρ := by
  have c6 := accxC6_base cfg ae env st m n hn
  have c19 : (accxP1 cfg st m).base.eval env ae = n + 15 + 4 :=
    accxPairAfter_base cfg ae env _ m 6 _ c6
  have c23 : (accxP2 cfg st m).base.eval env ae = n + 15 + 4 + 4 :=
    accxPairAfter_base cfg ae env _ m 10 _ c19
  have k : ∀ i j, (site i).eval env ae = S + i → aB + (S + i) = j → aB + (site i).eval env ae = j :=
    fun i j h1 h2 ↦ by rw [h1]; exact h2
  simp only [accxAllocCom, accxHeadCom, accxTailCom, autoComX, autoBodyX, pairsCom, measComX,
    FormalRV.QParamPPM.QuarterRotEncapsulation.c_eval_useq_rw]
  rw [accxPairCom_eq cfg ae dim env m (accxC cfg st m 6) 6 _ _ _ (site 3) (site 4) _ _ _ p1 q1 c6
      (k 3 _ (hs 3) hp1) (k 4 _ (hs 4) hq1),
    accxPairCom_eq cfg ae dim env m (accxP1 cfg st m) 10 _ _ _ (site 5) (site 6) _ _ _ p2 q2 c19
      (k 5 _ (hs 5) hp2) (k 6 _ (hs 6) hq2),
    accxPairCom_eq cfg ae dim env m (accxP2 cfg st m) 14 _ _ _ (site 7) (site 8) _ _ _ p3 q3 c23
      (k 7 _ (hs 7) hp3) (k 8 _ (hs 8) hq3),
    autoPrepComA_channel cfg ae dim env st (site 0) n S hn ((hs 0).trans (Nat.add_zero S))
      x y z p1 q1 p2 q2 p3 q3 hx hy hz hp1 hq1 hp2 hq2 hp3 hq3]
  simp [accxRec, accxC, afterMeas, afterAuto, groundAxis, wireOf, FormalRV.Symbolic.NExpr.eval,
    zFrame, xFrame, hn, hs, ← hqa, ← hqb, ← hqc, ← hx, ← hy, ← hz, Nat.add_assoc]

set_option maxHeartbeats 3200000 in
/-- ★★ **The allocated S-ACCX template is `CCX` on its operands, then junk**, on every input
clean on the parity workspace and the template's 27 records. -/
theorem accx_lowering (st : ACursor) (m site : Nat → GExpr) (a b c : GExpr) (n S : Nat)
    (hn : st.base.eval env ae = n) (hs : ∀ i, (site i).eval env ae = S + i)
    (qa qb qc x y z p1 q1 p2 q2 p3 q3 : Fin dim)
    (hqa : cfg.dataOff.eval env ae + a.eval env ae = qa)
    (hqb : cfg.dataOff.eval env ae + b.eval env ae = qb)
    (hqc : cfg.dataOff.eval env ae + c.eval env ae = qc)
    (hx : aB + S = x) (hy : aB + (S + 1) = y) (hz : aB + (S + 2) = z) (hp1 : aB + (S + 3) = p1)
    (hq1 : aB + (S + 4) = q1) (hp2 : aB + (S + 5) = p2) (hq2 : aB + (S + 6) = q2)
    (hp3 : aB + (S + 7) = p3) (hq3 : aB + (S + 8) = q3)
    (hda : (qa : Nat) < aB) (hdb : (qb : Nat) < aB) (hdc : (qc : Nat) < aB)
    (hab : qa ≠ qb) (hac : qa ≠ qc) (hbc : qb ≠ qc)
    (hA : aB + S + 9 ≤ mB) (hR : mB + n + 27 ≤ MA) (hM : MA < dim)
    (ρ : DensityMat dim) (hρ : CleanOn dim (pool MA (mB + n) (mB + n + 27)) ρ) :
    c_eval (accxAllocCom cfg st ae dim env m site a b c) ρ =
      autoJunkX qc x y z p1 q1 p2 q2 p3 q3
        (mB + n) (mB + (n + 1)) (mB + (n + 2)) (mB + (n + 3)) (mB + (n + 4)) (mB + (n + 5))
        (mB + (n + 6)) (mB + (n + 7)) (mB + (n + 8)) (mB + (n + 9)) (mB + (n + 10))
        (mB + (n + 11)) (mB + (n + 12)) (mB + (n + 13)) (mB + (n + 14)) (mB + (n + 15))
        (mB + (n + 16)) (mB + (n + 17)) (mB + (n + 18)) (mB + (n + 19)) (mB + (n + 20))
        (mB + (n + 21)) (mB + (n + 22)) (mB + (n + 23)) (mB + (n + 24)) (mB + (n + 25))
        (mB + (n + 26)) (conjBy (ccxP qa qb qc) ρ) := by
  have nab : (qa : Nat) ≠ qb := fun e ↦ hab (Fin.ext e)
  have nac : (qa : Nat) ≠ qc := fun e ↦ hac (Fin.ext e)
  have nbc : (qb : Nat) ≠ qc := fun e ↦ hbc (Fin.ext e)
  have fz : ∀ (w : Nat) (g : GExpr), cfg.dataOff.eval env ae + g.eval env ae ≠ w →
      ComFresh w (zFrame cfg ae dim env g) := fun w g hw ↦ by
    refine fresh_frameCom cfg ae dim env _ _ (fun f hf ↦ ?_)
    simp only [List.mem_singleton] at hf; subst hf
    simpa only [wireOf, FormalRV.Symbolic.NExpr.eval] using hw
  have hlt := accx_data_lt aB S mB hx hy hz hp1 hq1 hp2 hq2 hp3 hq3 hda hdb hdc hA
  rw [accxAllocCom_channel cfg ae dim env st m site a b c n S hn hs qa qb qc x y z p1 q1 p2 q2
    p3 q3 hqa hqb hqc hx hy hz hp1 hq1 hp2 hq2 hp3 hq3]
  refine auto_ccx_channel qa qb qc x y z p1 q1 p2 q2 p3 q3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _ _ (zFrame cfg ae dim env a) (zFrame cfg ae dim env b)
    (xFrame cfg ae dim env c) (zFrame cfg ae dim env c) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ρ ?_
  · exact accx_hD aB S hx hy hz hp1 hq1 hp2 hq2 hp3 hq3 hda hdb hdc nab nac nbc
  · exact accx_recs_nodup mB n MA hR
  · intro r hr
    rcases accx_recs_mem hr with h | h <;> omega
  · intro r hr hmem
    have h1 := accx_recs_mem hr
    have h2 := hlt r hmem
    omega
  · intro σ; rw [zFrame_pad, hqa]
  · intro σ; rw [zFrame_pad, hqb]
  · intro σ; rw [zFrame_pad, hqc]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    -- `r` is a bound name here, so substituting it is harmless
    rcases hr with rfl | rfl | rfl <;>
      exact ⟨fz _ _ (by omega), fz _ _ (by omega), fz _ _ (by omega)⟩
  · exact fz _ _ (by omega)
  · exact fz _ _ (by omega)
  · rw [← hqc]
    exact hrel_of_conj dim (by omega) _ _ (xFrame_pad cfg ae dim env c)
      (zFrame_pad cfg ae dim env c) (hP_z' dim)
  · refine cleanOn_mono (fun w hw ↦ ?_) hρ
    rw [mem_pool]
    rcases accx_recs_mem hw with h | h <;> omega

end

end FormalRV.Descent.Passes
