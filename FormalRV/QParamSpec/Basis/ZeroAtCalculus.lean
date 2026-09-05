/-
  FormalRV.QParamSpec.BasisZeroAt
  ───────────────────────────────
  **`ZeroAt` AND ITS TRANSPORT CALCULUS — a wire is `|0>` in a state, and what preserves that.**

  `ZeroAt dim q rho` says wire `q` is `|0>` in `rho`: the state is supported in the range of the
  zero-projector.  It is the shape every ANCILLA-CLEANLINESS obligation in the tree is written in.

  ⚠ NONE OF THIS IS ABOUT GROVER.  Both the definition and the calculus lived in
  `QParamSpec/Grover.lean` (§4 and §16) because Grover's `A` line was the first to need them;
  `Audit/Vanilla/WorkBandLinearity.lean` already reached `ZeroAt`, `zeroAt_add` and
  `zeroAt_pureOf` through that file.  They are general, so they are here.

  The calculus covers the canonical path: conjugation by a COMMUTING unitary (`zeroAt_conj`,
  `zeroAt_conj_range`), the two `BaseCom` leaves (`zeroAt_cskip`, `zeroAt_embedU_fresh`), `useq`,
  `+`, `meas`, and the initial state `pureOf`.

  ⚠⚠ **WHAT THE CALCULUS DOES NOT DO.**  Every lemma here is at a SINGLE wire.  The natural
  invariant for an ancilla BAND is the band product `∏_{j<w} proj (base+j) dim false`, and NO
  bridge between the two shapes exists yet.  That gap is why `grover_A` is still open, and it is
  recorded at the obligation in `Examples/Grover/` rather than here.
-/

import FormalRV.QParamSpec.Norm
import FormalRV.Core.UComUnitary
import FormalRV.Shor.ProgramAdapters.Semantics.Measured.CircBornRail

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

/-- ★★★★ **CONJUGATION BY A COMMUTING UNITARY.**  Hypothesis is FULL commutation. -/
theorem zeroAt_conj :
    ∀ (d q : Nat) (U : Square d) (ρ : DensityMat d),
      proj q d false * U = U * proj q d false → ZeroAt d q ρ → ZeroAt d q (U * ρ * Uᴴ) := by
  intro d q U ρ hc h
  show proj q d false * (U * ρ * Uᴴ) = U * ρ * Uᴴ
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hc, Matrix.mul_assoc U (proj q d false) ρ, h]

/-- ★★★★★ **THE RULE THE `mcz` ENDGAME ACTUALLY NEEDS — MISSING FROM THE SUBMISSION.**
    `U` need only map `range P` into `range P` (`P·U·P = U·P`), which is STRICTLY WEAKER than
    the commutation `zeroAt_conj` demands: `U = X q` satisfies `P·U·P = 0 = ` nothing useful,
    and `P·U ≠ U·P`.  The blocker's stated goal `P * V * P = V * P` feeds THIS lemma, not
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

/-- SKIP — the fold seed of EVERY lowered `forRange` (`GateLangLower.lean:166`) and the false
    branch of every lowered `.cif` (`:86`).  Omitted from the submission; without it the
    calculus cannot traverse one loop. -/
theorem zeroAt_cskip :
    ∀ (d q : Nat) (ρ : DensityMat d), ZeroAt d q ρ → ZeroAt d q (c_eval Com.cskip ρ) :=
  fun _ _ _ h => h

/-- ★★★★ **THE DISJOINT-WIRE LEAF RULE** at an arbitrary `BaseUCom`.  Covers the elaborated
    `.CCX` leaf: `Gate.toUCom d (Gate.CCX a b c) = BaseUCom.CCX a b c` by `rfl` (verified), so
    `BaseUCom.fresh_CCX_mp` feeds it.  ⚠ It does NOT cover the `mcz` phase kick, whose control
    wire `anc+n-3` is itself an ancilla in `A`'s band. -/
theorem zeroAt_embedU_fresh :
    ∀ (d q : Nat) (u : BaseUCom d), BaseUCom.is_fresh q u →
      ∀ ρ : DensityMat d, ZeroAt d q ρ → ZeroAt d q (c_eval (Com.embedU u) ρ) :=
  fun d q u hfr ρ h =>
    zeroAt_conj d q (uc_eval u) ρ (FormalRV.SQIRPort.pad_u_comm_uc_eval_of_fresh q u hfr _) h

/-- SEQ. -/
theorem zeroAt_useq :
    ∀ (d q : Nat) (c1 c2 : BaseCom d),
      (∀ ρ : DensityMat d, ZeroAt d q ρ → ZeroAt d q (c_eval c1 ρ)) →
      (∀ ρ : DensityMat d, ZeroAt d q ρ → ZeroAt d q (c_eval c2 ρ)) →
        ∀ ρ : DensityMat d, ZeroAt d q ρ → ZeroAt d q (c_eval (Com.useq c1 c2) ρ) :=
  fun d q c1 c2 h1 h2 ρ h => h2 _ (h1 ρ h)

/-- `ZeroAt` is closed under `+` — consumed by `zeroAt_meas` below.  (Contrast "is a pure
    state", which is NOT closed under `+`.)  ⚠ It discharges nothing for `HoareDensity`:
    `HTriple` is not in this file's import closure. -/
theorem zeroAt_add :
    ∀ (d q : Nat) (ρ σ : DensityMat d), ZeroAt d q ρ → ZeroAt d q σ → ZeroAt d q (ρ + σ) := by
  intro d q ρ σ h1 h2
  show proj q d false * (ρ + σ) = ρ + σ
  rw [Matrix.mul_add, h1, h2]

/-- ★★★★★ **THE MEASUREMENT LEAF RULE.**  `Com.meas` at a wire off the band preserves `ZeroAt`.
    This is what carries `A` through the record loop: `Circ.mzInto q rec` is
    `.seq (.measure q rec) (.cif rec (.X q))` (`GateLang.lean`, `Circ.mzInto`) and BOTH lower to
    `Com.meas` (`GateLangLower.lean`'s `.measure` / `.cif` arms).
    ⚠ **THE TWO MEASURED WIRES ARE NO LONGER THE SAME WIRE.**  Under `Circ.mzRecord` both were the
    INPUT wire `q < n ≤ anc`; the migrated cell measures `q` and then the RECORD wire `rec`, and it
    is `W`'s `anc + (n−2) ≤ rec` that keeps the second one off the ancilla band too.  Both
    instantiations of `m` therefore still satisfy `q ≠ m` for `q` in `A`'s band — but that now takes
    two clauses of `W`, not one, and the honest statement of the reason is this one. -/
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

/-- ★ **THE BASE CASE.**  `groverA`'s input `pureOf dim (fun _ => false)` is `ZeroAt` at every
    in-range wire. -/
theorem zeroAt_pureOf :
    ∀ (d q : Nat) (f : Nat → Bool), q < d → f q = false → ZeroAt d q (pureOf d f) := by
  intro d q f hq hf
  show proj q d false * (f_to_vec d f * (f_to_vec d f)ᴴ) = _
  rw [← Matrix.mul_assoc, proj_false_on_f_to_vec d q hq f, hf]
  simp only [Bool.false_eq_true, if_false]
  rfl

end FormalRV.QParamSpec.BasisZeroAt
