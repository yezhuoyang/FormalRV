import FormalRV.QParamSpecPPM.ScopedGuardedPacket

/-! Parametric ascending loops of guarded regions. All body proofs are instantiated at
runtime ordinals; the target remains a loop. The new cross-iteration condition is read-only
access to earlier guards. The actual record allocator still checks the symbolic body even
for a zero-trip loop, and the same error/amplification folds as coherent compilation are used. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.GuardedRegionComposition

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpecPPM.ApproximateRegionComposition (ampFoldL)

theorem junk_append {dim : Nat} (J : Nat → DensityMat dim → DensityMat dim)
    (xs ys : List Nat) (seed : DensityMat dim → DensityMat dim) :
    junkFoldL J (xs ++ ys) seed = junkFoldL J ys (junkFoldL J xs seed) := by
  induction xs generalizing seed with
  | nil => rfl
  | cons x xs ih => exact ih (J x ∘ seed)

theorem error_append (ε L K : Nat → ℝ) (xs ys : List Nat) (e A : ℝ) :
    errorFoldL ε L K (xs ++ ys) e A =
      errorFoldL ε L K ys (errorFoldL ε L K xs e A) (ampFoldL K xs A) := by
  induction xs generalizing e A with
  | nil => rfl
  | cons x xs ih => exact ih (L x * e + ε x * A) (K x * A)

theorem range (dim D M r p n : Nat) (G : Nat → List Nat) (F S : Nat → BaseCom dim)
    (J : Nat → DensityMat dim → DensityMat dim) (ε K L B : Nat → ℝ)
    (hr : D ≤ r) (hb : r + p * n ≤ M) (hM : M < dim)
    (hc : ∀ k < n, Capsule dim D M (r + p * k) (r + p * (k + 1))
      (G k) (F k) (S k) (J k) (ε k) (K k) (L k) (B k))
    (hread : ∀ i j, i < j → j < n → ReadsOnly (G i) (S j)) :
    Capsule dim D M r (r + p * n) ((List.range n).flatMap G)
      ((List.range n).foldl (fun C k ↦ Com.useq C (F k)) Com.cskip)
      ((List.range n).foldl (fun C k ↦ Com.useq C (S k)) Com.cskip)
      (junkFoldL J (List.range n) id) (errorFoldL ε L K (List.range n) 0 1)
      (ampFoldL K (List.range n) 1) (ampFoldL L (List.range n) 1)
      (ampFoldL B (List.range n) 1) := by
  induction n with
  | zero =>
    simpa only [List.range_zero, List.flatMap_nil, List.foldl_nil, Nat.mul_zero, Nat.add_zero,
      junkFoldL, errorFoldL, ampFoldL] using
      of_plain (ApproximateRegionComposition.skip dim D M r hr (by simpa using hb) hM)
  | succ n ih =>
    have hn : r + p * n ≤ M := by rw [Nat.mul_succ] at hb; omega
    have hprefix := ih hn (fun k hk ↦ hc k (by omega))
      (fun i j hij hj ↦ hread i j hij (by omega))
    have hlast := hc n (by omega)
    have hreads : ReadsOnly ((List.range n).flatMap G) (S n) := by
      intro w hw
      obtain ⟨i, hi, hw⟩ := List.mem_flatMap.mp hw
      exact hread i n (List.mem_range.mp hi) (by omega) w hw
    have hh := hprefix.seq hlast hreads
    simpa only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, junk_append, error_append, junkFoldL, errorFoldL, ampFoldL,
      List.foldl_append, List.foldl_cons,
      List.foldl_nil] using hh

#verify_clean range
#verify_clean junk_append
#verify_clean error_append

end FormalRV.QParamSpecPPM.GuardedRegionComposition

namespace FormalRV.QParamSpecPPM.ScopedGuardedPacket

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM FormalRV.QParamPPM.ToCirc
open FormalRV.QParamSpecPPM.ContextualAllocation FormalRV.QParamSpecPPM.Junk
open FormalRV.QParamSpecPPM.GuardedRegionComposition
open FormalRV.QParamSpecPPM.ApproximateRegionComposition (ampFoldL)

theorem Packet.forRange {gs : GadgetEnv} {sf : Nat} {cfg : Placement} {s0 : Cursor}
    {ae : ArrEnv} {dim : Nat} {env : VarEnv} {off D M : Nat} {body : Circ}
    {target : QParamPPMAST} (v : String) (lo hi : GExpr) (bodyAfter : Cursor) (bodyCirc : Circ)
    (r pitch : Nat) (G : Nat → List Nat) (F S : Nat → BaseCom dim)
    (J : Nat → DensityMat dim → DensityMat dim) (ε K L B : Nat → ℝ)
    (layout : recordLayoutOK v hi target = true)
    (hsyntax : allocCircAt cfg.ancBase cfg.mBase cfg.measAnc cfg.dataOff
      (.add s0.base (.mul (.sub (.var v) lo) (recordPitch v hi (mWidth target))))
      s0.cmap target = some (bodyCirc, bodyAfter.base, bodyAfter.cmap))
    (hr : D ≤ r) (hb : r + pitch * (hi.eval env ae - lo.eval env ae) ≤ M) (hM : M < dim)
    (hbody : ∀ k < hi.eval env ae - lo.eval env ae,
      Packet gs sf cfg
        ⟨.add s0.base (.mul (.sub (.var v) lo) (recordPitch v hi (mWidth target))), s0.cmap⟩
        bodyAfter ae dim ((v, lo.eval env ae + k) :: env) off D M
        (r + pitch * k) (r + pitch * (k + 1)) (G k) body target (F k) (S k) (J k)
        (ε k) (K k) (L k) (B k))
    (hread : ∀ i j, i < j → j < hi.eval env ae - lo.eval env ae → ReadsOnly (G i) (S j)) :
    Packet gs (sf + 1) cfg s0
      ⟨.add s0.base (.mul (.sub hi lo) (recordPitch v hi (mWidth target))), s0.cmap⟩
      ae dim env off D M r (r + pitch * (hi.eval env ae - lo.eval env ae))
      ((List.range (hi.eval env ae - lo.eval env ae)).flatMap G)
      (.forRange v lo hi body) (.forRange v lo hi target)
      ((List.range (hi.eval env ae - lo.eval env ae)).foldl
        (fun C k ↦ Com.useq C (F k)) Com.cskip)
      ((List.range (hi.eval env ae - lo.eval env ae)).foldl
        (fun C k ↦ Com.useq C (S k)) Com.cskip)
      (junkFoldL J (List.range (hi.eval env ae - lo.eval env ae)) id)
      (errorFoldL ε L K (List.range (hi.eval env ae - lo.eval env ae)) 0 1)
      (ampFoldL K (List.range (hi.eval env ae - lo.eval env ae)) 1)
      (ampFoldL L (List.range (hi.eval env ae - lo.eval env ae)) 1)
      (ampFoldL B (List.range (hi.eval env ae - lo.eval env ae)) 1) :=
  ⟨SourceExecution.At.forRange v lo hi S (fun k hk ↦ (hbody k hk).source),
    AllocatedAs.forRange_bounded v lo hi target F bodyCirc layout hsyntax
      (fun k hk ↦ (hbody k hk).allocated),
    GuardedRegionComposition.range dim D M r pitch _ G F S J ε K L B hr hb hM
      (fun k hk ↦ (hbody k hk).region) hread⟩

#verify_clean Packet.forRange

end FormalRV.QParamSpecPPM.ScopedGuardedPacket
