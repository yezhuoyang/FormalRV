import FormalRV.Audit.Gidney2025.Semantic.Arithmetic.Adders.ConstAdders
import FormalRV.QParamSpec.Hoare.Frame.ResetFrame

/-! # THE MEASURED NO-CARRY ADDER AVOIDS EVERY WIRE OUTSIDE ITS RAILS AND ITS RECORD BAND

`ComAvoids` certificates for `gidneyAddNoCarry`'s lowered command and its cells.  Moved out of
`HoareTailRow` (2026-09-15) so that the coherent adder channel (`HoareAddNoCarryCoherent`) and
the coherent first-loop row (`HoareLoop1Coherent`) can use them without importing the tail row,
which itself consumes the first-loop row. -/

set_option autoImplicit false

namespace FormalRV.Audit.Gidney2025.HoareAddNoCarryAvoids

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.Hoare

theorem fpCell_avoids (dim off q : Nat) :
    ∀ k, (∀ i, i < 3 * (k + 2) → q ≠ off + i) →
      ComAvoids q (FormalRV.Examples.MeasAdder.fpCell dim off k) := by
  intro k hk
  cases k with
  | zero =>
    refine .useq (.embedU _ (BaseUCom.fresh_CCX_mp _ _ _ _ (hk 0 (by omega)) (hk 1 (by omega))
      (hk 2 (by omega)))) (.useq (.embedU _ ((BaseUCom.fresh_CNOT _ _ _).mp
        ⟨hk 2 (by omega), hk 3 (by omega)⟩)) (.embedU _ ((BaseUCom.fresh_CNOT _ _ _).mp
        ⟨hk 2 (by omega), hk 4 (by omega)⟩)))
  | succ J =>
    refine .useq (.embedU _ (BaseUCom.fresh_CCX_mp _ _ _ _ (hk _ (by omega)) (hk _ (by omega))
      (hk _ (by omega)))) (.useq (.embedU _ ((BaseUCom.fresh_CNOT _ _ _).mp
        ⟨hk _ (by omega), hk _ (by omega)⟩)) (.useq (.embedU _ ((BaseUCom.fresh_CNOT _ _ _).mp
        ⟨hk _ (by omega), hk _ (by omega)⟩)) (.embedU _ ((BaseUCom.fresh_CNOT _ _ _).mp
        ⟨hk _ (by omega), hk _ (by omega)⟩))))

theorem fixCom_avoids (dim Q0 Q1 A q : Nat) (lam : ℝ) (h0 : q ≠ Q0) (h1 : q ≠ Q1) (hA : q ≠ A) :
    ComAvoids q (FormalRV.Examples.MeasAdder.fixCom dim Q0 Q1 A lam) := by
  refine .useq (.embedU _ h1) (.useq (.embedU _ ?_) (.useq (.embedU _ h1) (.embedU _ hA)))
  simp only [BaseUCom.controlled_Rz, BaseUCom.Rz, BaseUCom.CNOT, BaseUCom.is_fresh]
  exact ⟨h0, ⟨h0, h1⟩, h1, ⟨h0, h1⟩, h1⟩

theorem relCom_avoids (dim Q0 Q1 A CB q : Nat) (lam : ℝ) (h0 : q ≠ Q0) (h1 : q ≠ Q1)
    (hA : q ≠ A) (hC : q ≠ CB) :
    ComAvoids q (FormalRV.Examples.MeasAdder.relCom dim Q0 Q1 A CB lam) :=
  .useq (.embedU _ hA) (.useq (.meas A hA.symm (.embedU _ hC) .cskip)
    (.meas CB hC.symm (fixCom_avoids dim Q0 Q1 A q lam h0 h1 hA) .cskip))

theorem ncCell_avoids (dim off N CB q k : Nat) (hk : k < N - 1)
    (hoff : ∀ i, i < 3 * N → q ≠ off + i) (hcb : q ≠ CB + k) :
    ComAvoids q (MeasAdderShared.ncCell dim off N CB k) := by
  unfold MeasAdderShared.ncCell
  split
  · refine .useq (.embedU _ ((BaseUCom.fresh_CNOT _ _ _).mp ⟨hoff 2 (by omega), hoff 4 (by omega)⟩))
      (.useq (.embedU _ ((BaseUCom.fresh_CNOT _ _ _).mp ⟨hoff 2 (by omega), hoff 3 (by omega)⟩))
        (.useq (.embedU _ (hoff 2 (by omega)))
          (.useq (.meas _ (hoff 2 (by omega)).symm (.embedU _ hcb) .cskip)
            (.meas _ hcb.symm (.useq (.embedU _ (hoff 1 (by omega))) (.useq (.embedU _ ?_)
              (.useq (.embedU _ (hoff 1 (by omega))) (.embedU _ (hoff 2 (by omega))))))
              .cskip))))
    simp only [FormalRV.SQIRPort.controlled_Rz, BaseUCom.controlled_Rz, BaseUCom.Rz,
      BaseUCom.CNOT, BaseUCom.is_fresh]
    exact ⟨hoff 0 (by omega), ⟨hoff 0 (by omega), hoff 1 (by omega)⟩, hoff 1 (by omega),
      ⟨hoff 0 (by omega), hoff 1 (by omega)⟩, hoff 1 (by omega)⟩
  · rename_i hne
    have hm : 1 ≤ N - 2 - k := by omega
    refine .useq (.embedU _ ((BaseUCom.fresh_CNOT _ _ _).mp ⟨hoff _ (by omega), hoff _ (by omega)⟩))
      (.useq (.embedU _ ((BaseUCom.fresh_CNOT _ _ _).mp ⟨hoff _ (by omega), hoff _ (by omega)⟩))
        (.useq (.embedU _ ((BaseUCom.fresh_CNOT _ _ _).mp ⟨hoff _ (by omega), hoff _ (by omega)⟩))
          (relCom_avoids dim _ _ _ _ q _ (hoff _ (by omega)) (hoff _ (by omega))
            (hoff _ (by omega)) hcb)))

theorem addNoCarryComAt_avoids (dim off W CB q : Nat)
    (hoff : ∀ i, i < 3 * W → q ≠ off + i) (hcb : ∀ i, i < W - 1 → q ≠ CB + i) :
    ComAvoids q (ConstAdders.addNoCarryComAt dim off W CB) := by
  unfold ConstAdders.addNoCarryComAt
  refine .useq (ComAvoids.foldl_range q (W - 1) _ ?_)
    (.useq (ComAvoids.foldl_range q W _ ?_) (ComAvoids.foldl_range q (W - 1) _ ?_))
  · intro k hk
    exact fpCell_avoids dim off q k (fun i hi ↦ hoff i (by omega))
  · intro k hk
    exact .embedU _ ((BaseUCom.fresh_CNOT _ _ _).mp ⟨hoff _ (by omega), hoff _ (by omega)⟩)
  · intro k hk
    exact ncCell_avoids dim off W CB q k hk hoff (hcb k hk)

end FormalRV.Audit.Gidney2025.HoareAddNoCarryAvoids
