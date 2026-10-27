/-
  FormalRV.QParamSpec.Basis.CascadeBasis — ★★★★★ **A CX CASCADE AT TWO ARBITRARY STRIDES.**

      for 0 ≤ i < n:  CX(cBase + cStride*i, tBase + tStride*i)

  ★ `Gidney2025.prog`'s `cxCascade` is this at general strides; `accYSwapG` (both papers) is it
  three times at stride ONE.  `Corpus.MulConstBasis` takes its stride-one cascade from here rather
  than repeating the induction.

  ⚠⚠ **THE SEPARATION HYPOTHESIS IS CROSS-INDEX, AND THAT IS THE WHOLE CONTENT OF THIS FILE.**
  `∀ i k, i < n → k < n → cBase + cStride*i ≠ tBase + tStride*k` — NOT the same-index form
  `cBase + cStride*i ≠ tBase + tStride*i`.  The same-index form permits the two bands to
  INTERLEAVE, and then trip `i` writes a wire trip `i+1` reads as its control, so the cascade is
  not a per-wire XOR at all.  `Gidney2025.prog` shipped the same-index form and the block was
  FALSE at 148 of the 482 settings it admitted (repaired 2026-08-26).

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QParamSpec.Basis.Rail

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
  FormalRV.BQAlgo.Gate.applyNat (ascGate (cascGateS cB cS tB tS) m) f

theorem cascActS_zero (cB cS tB tS : Nat) (f : BasisFn) : cascActS cB cS tB tS 0 f = f := rfl

theorem cascActS_succ (cB cS tB tS m : Nat) (f : BasisFn) :
    cascActS cB cS tB tS (m + 1) f
      = update (cascActS cB cS tB tS m f) (tB + tS * m)
          (xor (cascActS cB cS tB tS m f (tB + tS * m))
               (cascActS cB cS tB tS m f (cB + cS * m))) := by
  simp only [cascActS, applyNat_ascGate_succ, cascGateS]
  rfl

/-- ★ **THE FRAME.**  A wire the TARGET band does not name is untouched. -/
theorem cascActS_off (cB cS tB tS : Nat) (f : BasisFn) :
    ∀ m (w : Nat), (∀ i, i < m → w ≠ tB + tS * i) → cascActS cB cS tB tS m f w = f w := by
  intro m
  induction m with
  | zero => intro w _; rfl
  | succ k ih =>
      intro w hw
      rw [cascActS_succ, update_neq _ _ _ _ (hw k (by omega))]
      exact ih w (fun i hi => hw i (by omega))

/-- ★★★★★ **THE TARGET BAND, XORED WITH THE CONTROL BAND.**

⚠⚠ `hdisj` IS CROSS-INDEX ON PURPOSE.  It is what keeps the CONTROL band readable on every trip;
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
    FormalRV.BQAlgo.Gate.WellTyped dim (cascGateS cB cS tB tS i) := ⟨hc, ht, hne⟩

theorem cascGateS_ascGate_wellTyped (dim cB cS tB tS n : Nat) (h0 : 0 < dim)
    (hc : ∀ i, i < n → cB + cS * i < dim) (ht : ∀ i, i < n → tB + tS * i < dim)
    (hne : ∀ i, i < n → cB + cS * i ≠ tB + tS * i) :
    FormalRV.BQAlgo.Gate.WellTyped dim (ascGate (cascGateS cB cS tB tS) n) :=
  ascGate_wellTyped _ h0 n (fun i hi => cascGateS_wellTyped dim cB cS tB tS i (hc i hi)
    (ht i hi) (hne i hi))

/-- ★ the cell, lowered — no gadget table involved. -/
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

/-- ★★★★★ **THE LOOP LOWERS TO THE `Gate` TREE.** -/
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
