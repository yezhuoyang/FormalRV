import FormalRV.QParamSpec.Hoare.Measure.MeasuredUncompute
import FormalRV.QParamSpec.Basis.CZBasis
import FormalRV.QParam.ExE_Loops
import FormalRV.QParamSpec.Hoare.Frame.ResetFrame
import FormalRV.QParamSpec.Basis.FlipCovariance

/-!
# Covariance of lowered cells under an `X` on an untouched wire

A record that an earlier release left as a uniform mixture stays one through a later command that
never touches it (`Basis.cEval_mix`), once the command is covariant under an `X` on that wire
(`XCov`, `QParamSpec/Basis/FlipCovariance.lean`).  These are the covariance facts of the cells the
lowering produces beyond the gate-level ones there: a measured copy into a record (`writeCell`), the controlled phase `CZ` as lowered
(`BasisCZ.czCom`), and an ascending loop of cells (`comAsc`).
-/

set_option autoImplicit false

namespace FormalRV.QParamSpec.Hoare

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.ProgramAdapters.CircMeasuredRailBridge (writeCell)
open FormalRV.QParamSpec.Basis (XCov XCov_useq XCov_meas XCov_skip XCov_X XCov_embedU uc_eval_app1_comm
  X_CNOTg uc_eval_X_eq)
open FormalRV.QParamSpec.BasisCZ (czCom czUCom)
open FormalRV.QParam.ExE (comAsc)

variable {dim : Nat}

/-- `CZ(x, y)` as lowered does not see an `X` on another wire -/
theorem XCov_czCom {w x y : Nat} (hw : w < dim) (hx : x < dim) (hy : y < dim) (hxy : x ≠ y)
    (hwx : w ≠ x) (hwy : w ≠ y) : XCov dim w (czCom dim x y) := by
  refine XCov_embedU dim w _ ?_
  have hR : ∀ (θ : ℝ) (q : Nat), q ≠ w →
      Commute (uc_eval (BaseUCom.Rz θ q : BaseUCom dim)) (pad_u dim w σx) := fun θ q hq ↦
    uc_eval_app1_comm dim q w _ hq σx
  have hC : Commute (uc_eval (BaseUCom.CNOT x y : BaseUCom dim)) (pad_u dim w σx) := by
    have h := X_CNOTg dim w x y hw hx hy hxy hwx hwy
    rw [uc_eval_X_eq] at h
    exact h.symm
  exact ((((hR _ y (Ne.symm hwy)).mul_left hC).mul_left (hR _ y (Ne.symm hwy))).mul_left
    hC).mul_left (hR _ x (Ne.symm hwx))

/-- an `Rz` does not see an `X` on another wire -/
theorem XCov_Rz {w q : Nat} (θ : ℝ) (hwq : w ≠ q) :
    XCov dim w (Com.embedU (BaseUCom.Rz θ q) : BaseCom dim) :=
  XCov_embedU dim w _ (uc_eval_app1_comm dim q w _ (Ne.symm hwq) σx)

/-- a measured copy `q ↦ r` does not see an `X` on another wire -/
theorem XCov_writeCell {w q r : Nat} (hwq : w ≠ q) (hwr : w ≠ r) :
    XCov dim w (writeCell dim q r) :=
  XCov_meas dim w q _ _ hwq (XCov_X dim w r hwr) (XCov_skip dim w)

/-- an ascending loop is covariant when each of its cells is -/
theorem XCov_comAsc {w : Nat} (cell : Nat → BaseCom dim) :
    ∀ m, (∀ k, k < m → XCov dim w (cell k)) → XCov dim w (comAsc cell m)
  | 0, _ => XCov_skip dim w
  | m + 1, h =>
      XCov_useq dim w _ _ (XCov_comAsc cell m (fun k hk ↦ h k (by omega))) (h m (by omega))

#verify_clean XCov_czCom
#verify_clean XCov_comAsc

/-! ## Commands that never touch a wire

`ComAvoids w C` (`ResetFrame`): every gate of `C` is fresh on `w` and no measurement reads `w`; then
forgetting `w` commutes with `C` (`c_eval_forgetRest_comm`).  The cells' building blocks: -/

theorem ComAvoids_CNOT {w a b : Nat} (ha : w ≠ a) (hb : w ≠ b) :
    ComAvoids w (Com.embedU (BaseUCom.CNOT a b) : BaseCom dim) := ComAvoids.embedU _ ⟨ha, hb⟩

theorem ComAvoids_CCX {w a b c : Nat} (ha : w ≠ a) (hb : w ≠ b) (hc : w ≠ c) :
    ComAvoids w (Com.embedU (BaseUCom.CCX a b c) : BaseCom dim) :=
  ComAvoids.embedU _ ((BaseUCom.fresh_CCX w a b c).mp ⟨ha, hb, hc⟩)

theorem ComAvoids_H {w q : Nat} (h : w ≠ q) : ComAvoids w (Com.embedU (BaseUCom.H q) : BaseCom dim) :=
  ComAvoids.embedU _ h

theorem ComAvoids_X {w q : Nat} (h : w ≠ q) : ComAvoids w (Com.embedU (BaseUCom.X q) : BaseCom dim) :=
  ComAvoids.embedU _ h

theorem ComAvoids_Rz {w q : Nat} (θ : ℝ) (h : w ≠ q) :
    ComAvoids w (Com.embedU (BaseUCom.Rz θ q) : BaseCom dim) := ComAvoids.embedU _ h

theorem ComAvoids_czCom {w x y : Nat} (hx : w ≠ x) (hy : w ≠ y) : ComAvoids w (czCom dim x y) :=
  ComAvoids.embedU _ ⟨hx, ⟨hx, hy⟩, hy, ⟨hx, hy⟩, hy⟩

theorem ComAvoids_writeCell {w q r : Nat} (hq : w ≠ q) (hr : w ≠ r) :
    ComAvoids w (writeCell dim q r) :=
  ComAvoids.meas q (Ne.symm hq) (ComAvoids.embedU _ hr) ComAvoids.cskip

/-- an ascending loop avoids a wire when each of its cells does -/
theorem ComAvoids_comAsc {w : Nat} (cell : Nat → BaseCom dim) :
    ∀ m, (∀ k, k < m → ComAvoids w (cell k)) → ComAvoids w (comAsc cell m)
  | 0, _ => ComAvoids.cskip
  | m + 1, h => ComAvoids.useq (ComAvoids_comAsc cell m (fun k hk ↦ h k (by omega))) (h m (by omega))

#verify_clean ComAvoids_CCX
#verify_clean ComAvoids_czCom
#verify_clean ComAvoids_writeCell
#verify_clean ComAvoids_comAsc

end FormalRV.QParamSpec.Hoare
