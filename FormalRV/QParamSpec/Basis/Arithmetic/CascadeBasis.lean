import FormalRV.QParamSpec.Basis.Rail

/-!
# A CX cascade at two arbitrary strides

This module proves the action of the loop `CX(cBase + cStride*i, tBase + tStride*i)` for `i < n`, as used
by `Gidney2025.prog`'s `cxCascade` and, at stride one, by `accYSwapG`. Under the cross-index separation
hypothesis, which keeps the control and target bands from interleaving, the cascade is a per-wire XOR
(`cascActS_at`, `cascActS_off`). It also proves well-typedness (`cascGateS_wellTyped`) and the lowering
(`toBaseCom_cascS`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamSpec.BasisCascade

open FormalRV.QParamSpec.QParamSpec
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParamSpec.BasisRail
open FormalRV.Framework.BaseCom

/-- the cascade cell, as a `Gate`. -/
def cascGateS (cB cS tB tS : Nat) (i : Nat) : Gate := Gate.CX (cB + cS * i) (tB + tS * i)

/-- `m` trips of it. -/
def cascActS (cB cS tB tS m : Nat) (f : BasisFn) : BasisFn :=
  FormalRV.Arithmetic.Gate.applyNat (ascGate (cascGateS cB cS tB tS) m) f

theorem cascActS_zero (cB cS tB tS : Nat) (f : BasisFn) : cascActS cB cS tB tS 0 f = f := rfl

theorem cascActS_succ (cB cS tB tS m : Nat) (f : BasisFn) :
    cascActS cB cS tB tS (m + 1) f
      = update (cascActS cB cS tB tS m f) (tB + tS * m)
          (xor (cascActS cB cS tB tS m f (tB + tS * m))
               (cascActS cB cS tB tS m f (cB + cS * m))) := by
  simp only [cascActS, applyNat_ascGate_succ, cascGateS]
  rfl

/-- **The frame.**  A wire the target band does not name is untouched. -/
theorem cascActS_off (cB cS tB tS : Nat) (f : BasisFn) :
    ∀ m (w : Nat), (∀ i, i < m → w ≠ tB + tS * i) → cascActS cB cS tB tS m f w = f w := by
  intro m
  induction m with
  | zero => intro w _; rfl
  | succ k ih =>
      intro w hw
      rw [cascActS_succ, update_neq _ _ _ _ (hw k (by omega))]
      exact ih w (fun i hi => hw i (by omega))

/-- **The target band, xored with the control band.**

`hdisj` is cross-index on purpose.  It is what keeps the control band readable on every trip;
with only the same-index form, trip `k` could be reading a wire trip `j < k` has already written. -/
theorem cascActS_at (cB cS tB tS : Nat) (f : BasisFn) :
    ∀ m (j : Nat), j < m →
      (∀ i k, i < m → k < m → cB + cS * i ≠ tB + tS * k) →
      (∀ i k, i < m → k < m → i ≠ k → tB + tS * i ≠ tB + tS * k) →
      cascActS cB cS tB tS m f (tB + tS * j)
        = xor (f (tB + tS * j)) (f (cB + cS * j)) := by
  intro m
  induction m with
  | zero => intro j hj _ _; omega
  | succ k ih =>
      intro j hj hd ht
      rw [cascActS_succ]
      by_cases hjk : j = k
      · subst hjk
        rw [update_eq,
          cascActS_off cB cS tB tS f j (tB + tS * j)
            (fun i hi => ht j i (by omega) (by omega) (by omega)),
          cascActS_off cB cS tB tS f j (cB + cS * j)
            (fun i hi => hd j i (by omega) (by omega))]
      · rw [update_neq _ _ _ _ (ht j k (by omega) (by omega) hjk)]
        exact ih j (by omega)
          (fun i k' hi hk' => hd i k' (by omega) (by omega))
          (fun i k' hi hk' hne => ht i k' (by omega) (by omega) hne)

theorem cascGateS_wellTyped (dim cB cS tB tS i : Nat) (hc : cB + cS * i < dim)
    (ht : tB + tS * i < dim) (hne : cB + cS * i ≠ tB + tS * i) :
    FormalRV.Arithmetic.Gate.WellTyped dim (cascGateS cB cS tB tS i) := ⟨hc, ht, hne⟩

theorem cascGateS_ascGate_wellTyped (dim cB cS tB tS n : Nat) (h0 : 0 < dim)
    (hc : ∀ i, i < n → cB + cS * i < dim) (ht : ∀ i, i < n → tB + tS * i < dim)
    (hne : ∀ i, i < n → cB + cS * i ≠ tB + tS * i) :
    FormalRV.Arithmetic.Gate.WellTyped dim (ascGate (cascGateS cB cS tB tS) n) :=
  ascGate_wellTyped _ h0 n (fun i hi => cascGateS_wellTyped dim cB cS tB tS i (hc i hi)
    (ht i hi) (hne i hi))

/-- the cell, lowered — no gadget table involved. -/
theorem cascCellS_lower (genv : GadgetEnv) (dim cB cS tB tS i F : Nat)
    (env venv : List (String × Nat)) (aenv : ArrEnv := []) :
    (FormalRV.QParam.elabAt genv aenv (F + 1) (("i", 0 + i) :: env)
      (Circ.CX (GExpr.add (GExpr.lit cB) (GExpr.mul (GExpr.lit cS) (GExpr.var "i")))
        (GExpr.add (GExpr.lit tB) (GExpr.mul (GExpr.lit tS) (GExpr.var "i"))))).toBaseCom
        aenv dim venv 0
      = some (gateCom dim (cascGateS cB cS tB tS i)) := by
  show some (Com.embedU (BaseUCom.CNOT (0 + (cB + cS * (0 + i))) (0 + (tB + tS * (0 + i))))) = _
  simp only [Nat.zero_add, cascGateS]
  rfl

/-- **The loop lowers to the `Gate` tree.** -/
theorem toBaseCom_cascS (genv : GadgetEnv) (dim cB cS tB tS n F : Nat)
    (env venv : List (String × Nat)) (aenv : ArrEnv := []) :
    (FormalRV.QParam.unrollAsc
        (fun i => FormalRV.QParam.elabAt genv aenv (F + 1) (("i", 0 + i) :: env)
          (Circ.CX (GExpr.add (GExpr.lit cB) (GExpr.mul (GExpr.lit cS) (GExpr.var "i")))
            (GExpr.add (GExpr.lit tB) (GExpr.mul (GExpr.lit tS) (GExpr.var "i")))))
        n).toBaseCom aenv dim venv 0
      = some (gateCom dim (ascGate (cascGateS cB cS tB tS) n)) :=
  toBaseCom_unrollAsc_gate aenv venv 0 _ (cascGateS cB cS tB tS)
    (fun i => cascCellS_lower genv dim cB cS tB tS i F env venv aenv) n

end FormalRV.QParamSpec.BasisCascade
