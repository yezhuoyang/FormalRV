import FormalRV.QParamSpec.Norm
import FormalRV.Core.UComUnitary
import FormalRV.Shor.ProgramAdapters.Semantics.Measured.CircBornRail

/-!
# `ZeroAt` and its transport calculus

This module defines `ZeroAt dim q rho`, which says that wire `q` is `|0⟩` in `rho`, the form of
every ancilla-cleanliness obligation. It proves the transport rules along the canonical path:
conjugation by a commuting unitary (`zeroAt_conj`, `zeroAt_conj_range`), the `BaseCom` leaves
(`zeroAt_cskip`, `zeroAt_embedU_fresh`), `useq`, sums, measurement (`zeroAt_meas`) and the initial
state `pureOf` (`zeroAt_pureOf`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamSpec.BasisZeroAt

open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.Framework.BaseUCom (proj)
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge (pureOf)
open Matrix

/-- Wire `q` is `|0⟩` in `ρ`: the state is supported in the range of the zero-projector. -/
def ZeroAt (dim q : Nat) (ρ : DensityMat dim) : Prop := proj q dim false * ρ = ρ

/-- **Conjugation by a commuting unitary.**  Hypothesis is full commutation. -/
theorem zeroAt_conj :
    ∀ (d q : Nat) (U : Square d) (ρ : DensityMat d),
      proj q d false * U = U * proj q d false → ZeroAt d q ρ → ZeroAt d q (U * ρ * Uᴴ) := by
  intro d q U ρ hc h
  show proj q d false * (U * ρ * Uᴴ) = U * ρ * Uᴴ
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hc, Matrix.mul_assoc U (proj q d false) ρ, h]

/-- **The rule the `mcz` endgame actually needs — missing from the submission.**
    `U` need only map `range P` into `range P` (`P·U·P = U·P`), which is strictly weaker than
    the commutation `zeroAt_conj` demands: `U = X q` satisfies `P·U·P = 0 = ` nothing useful,
    and `P·U ≠ U·P`.  The blocker's stated goal `P * V * P = V * P` feeds this lemma, not
    `zeroAt_conj`. -/
theorem zeroAt_conj_range :
    ∀ (d q : Nat) (U : Square d) (ρ : DensityMat d),
      proj q d false * U * proj q d false = U * proj q d false →
        ZeroAt d q ρ → ZeroAt d q (U * ρ * Uᴴ) := by
  intro d q U ρ hc h
  show proj q d false * (U * ρ * Uᴴ) = U * ρ * Uᴴ
  have k1 : proj q d false * U * proj q d false * ρ * Uᴴ = proj q d false * (U * ρ * Uᴴ) := by
    rw [Matrix.mul_assoc (proj q d false * U) (proj q d false) ρ, h,
      Matrix.mul_assoc (proj q d false) U ρ, Matrix.mul_assoc (proj q d false) (U * ρ) Uᴴ]
  have k2 : proj q d false * U * proj q d false * ρ * Uᴴ = U * ρ * Uᴴ := by
    rw [hc, Matrix.mul_assoc U (proj q d false) ρ, h]
  exact k1.symm.trans k2

/-- Skip — the fold seed of every lowered `forRange` (`Circ.toBaseCom` in
    `FormalRV/Shor/Program/GateLangLower.lean`) and the false branch of every lowered `.cif`
    (`:86`).  Omitted from the submission; without it the calculus cannot traverse one loop. -/
theorem zeroAt_cskip :
    ∀ (d q : Nat) (ρ : DensityMat d), ZeroAt d q ρ → ZeroAt d q (c_eval Com.cskip ρ) :=
  fun _ _ _ h => h

/-- **The disjoint-wire leaf rule** at an arbitrary `BaseUCom`.  Covers the elaborated
    `.CCX` leaf: `Gate.toUCom d (Gate.CCX a b c) = BaseUCom.CCX a b c` by `rfl` (verified), so
    `BaseUCom.fresh_CCX_mp` feeds it.  It does not cover the `mcz` phase kick, whose control
    wire `anc+n-3` is itself an ancilla in `A`'s band. -/
theorem zeroAt_embedU_fresh :
    ∀ (d q : Nat) (u : BaseUCom d), BaseUCom.is_fresh q u →
      ∀ ρ : DensityMat d, ZeroAt d q ρ → ZeroAt d q (c_eval (Com.embedU u) ρ) :=
  fun d q u hfr ρ h =>
    zeroAt_conj d q (uc_eval u) ρ (FormalRV.SQIRPort.pad_u_comm_uc_eval_of_fresh q u hfr _) h

/-- Seq. -/
theorem zeroAt_useq :
    ∀ (d q : Nat) (c1 c2 : BaseCom d),
      (∀ ρ : DensityMat d, ZeroAt d q ρ → ZeroAt d q (c_eval c1 ρ)) →
      (∀ ρ : DensityMat d, ZeroAt d q ρ → ZeroAt d q (c_eval c2 ρ)) →
        ∀ ρ : DensityMat d, ZeroAt d q ρ → ZeroAt d q (c_eval (Com.useq c1 c2) ρ) :=
  fun _d _q _c1 _c2 h1 h2 ρ h => h2 _ (h1 ρ h)

/-- `ZeroAt` is closed under `+` — consumed by `zeroAt_meas` below.  (Contrast "is a pure
    state", which is not closed under `+`.)  It discharges nothing for `HoareDensity`:
    `HTriple` is not in this file's import closure. -/
theorem zeroAt_add :
    ∀ (d q : Nat) (ρ σ : DensityMat d), ZeroAt d q ρ → ZeroAt d q σ → ZeroAt d q (ρ + σ) := by
  intro d q ρ σ h1 h2
  show proj q d false * (ρ + σ) = ρ + σ
  rw [Matrix.mul_add, h1, h2]

/-- **The measurement leaf rule.**  `Com.meas` at a wire off the band preserves `ZeroAt`.
    This is what carries `A` through the record loop: `Circ.mzInto q rec` is
    `.seq (.measure q rec) (.cif rec (.X q))` (`GateLang.lean`, `Circ.mzInto`) and both lower to
    `Com.meas` (`GateLangLower.lean`'s `.measure` / `.cif` arms).
    **The two measured wires are different wires.**  The cell measures the input wire `q < n ≤ anc`
    and then the record wire `rec`, and it is `W`'s `anc + (n−2) ≤ rec` that keeps the second one
    off the ancilla band too.  Both instantiations of `m` therefore satisfy `q ≠ m` for `q` in `A`'s
    band, which takes two clauses of `W`. -/
theorem zeroAt_meas :
    ∀ (d q m : Nat) (c1 c2 : BaseCom d), q ≠ m →
      (∀ ρ : DensityMat d, ZeroAt d q ρ → ZeroAt d q (c_eval c1 ρ)) →
      (∀ ρ : DensityMat d, ZeroAt d q ρ → ZeroAt d q (c_eval c2 ρ)) →
        ∀ ρ : DensityMat d, ZeroAt d q ρ → ZeroAt d q (c_eval (Com.meas m c1 c2) ρ) := by
  intro d q m c1 c2 hqm h1 h2 ρ h
  show proj q d false
      * (c_eval c1 (proj m d true * ρ * (proj m d true)ᴴ)
          + c_eval c2 (proj m d false * ρ * (proj m d false)ᴴ)) = _
  rw [Matrix.mul_add,
    h1 _ (zeroAt_conj d q (proj m d true) ρ (pad_u_disjoint_comm' d q m _ _ hqm) h),
    h2 _ (zeroAt_conj d q (proj m d false) ρ (pad_u_disjoint_comm' d q m _ _ hqm) h)]
  rfl

/-- **The base case.**  `groverA`'s input `pureOf dim (fun _ => false)` is `ZeroAt` at every
    in-range wire. -/
theorem zeroAt_pureOf :
    ∀ (d q : Nat) (f : Nat → Bool), q < d → f q = false → ZeroAt d q (pureOf d f) := by
  intro d q f hq hf
  show proj q d false * (f_to_vec d f * (f_to_vec d f)ᴴ) = _
  rw [← Matrix.mul_assoc, proj_false_on_f_to_vec d q hq f, hf]
  simp only [Bool.false_eq_true, ite_false]
  rfl

end FormalRV.QParamSpec.BasisZeroAt
