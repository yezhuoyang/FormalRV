/-
  FormalRV.Descent.DepthPrice
  ═══════════════════════════
  **THE SYNTHESIS PRICE OF ANGLE DEPTH — what the exact inverse QFT costs once you stop
  pretending the PPM rotation alphabet is fault-tolerantly free.**

  ## The headline, in one sentence

  **Expressibility is exact and free; fault tolerance is priced; the price is named, not assumed.**

  `Descent/AngleDepth.lean` made the rotation angle a PARAMETER (`RAngleN.exp : Nat`,
  `RAngleN.val = π/2^exp`) and `Descent/RotN.lean` gave that parametric alphabet its MATRIX
  SEMANTICS by feeding `RotN.theta` into the repo's own, already angle-general
  `rotOf` (`PauliRotation/Semantics/Core.lean:52`).  So the exact inverse-QFT rung at every
  distance `d` is a genuine value of the PPM rotation layer, denoted exactly, with no `ε`
  (`Descent/RotN.lean:375 denote_rungRot`).  That is EXPRESSIBILITY and SEMANTICS, and it is free.

  It is **not** fault tolerance.  A rotation of depth `exp ≥ 4` is below the `π/8` (T) floor of the
  four-constructor `RAngle` alphabet (`Descent/Prims.lean:811 RAngle_representable_iff`), so the
  repo's lowering `PauliRotation/Compiler/ToPPM/Lowering.lean:91 lowerRot` — total over exactly
  those four constructors — has no arm for it.  Realizing it on a surface-code substrate costs
  MAGIC-STATE SYNTHESIS (Ross–Selinger), whose T-count grows like `Θ(log(1/ε))` per rotation.
  This module PRICES that, so nobody can read the exact-QFT result as a free lunch.

  ## What is delivered

  * **§0 — the rotation layer is UNITARY.**  `Approx.prod_dist_le` (`Descent/ApproxError.lean:46`)
    needs `‖·‖ ≤ 1` on every factor of both products.  `UnitaryNorm.norm_uc_eval_le_one`
    (`Descent/UnitaryNorm.lean:95`) supplies it on the CIRCUIT side; nothing in the repo supplied
    it on the ROTATION side.  §0 closes that: `axisMat` is Hermitian (`axisMat_conjTranspose`,
    by the same Kronecker induction as the existing `opsMat_mul_self`, `Core.lean:146`, and the
    existing `PPMDenote.pauli_conjTranspose`, `PPM/Semantics/PPMDenote.lean:73`), hence
    `rotOf θ (axisMat n P)` is unitary and `‖RotN.denote n r‖ ≤ 1`.
  * **§1 — the depth dichotomy**, one crisp theorem (`depth_dichotomy`): a `RotN` is realizable as
    a SINGLE rotation of the existing T-only IR, with the same matrix at EVERY width, **iff** its
    depth is `≤ 3`; and it is outside that IR — no `ofRot` preimage, no `RAngle` with its value —
    **iff** its depth is `≥ 4`.  The negative half is `Prims.RAngle_representable_iff` reused
    through `AngleDepth.RAngleN_not_representable`; nothing about the four-angle obstruction is
    reproved here.
  * **§2 — `SynthesisPrice`**, a STRUCTURE (never an axiom), in the established
    `CliffordTToPPMProgContract` style (`PPM/Gadgets/QFT/AQFTCliffordTBoundary.lean:57`).  It
    prices ONE rotation-layer target at ONE accuracy, and it has the two fields that make a price
    a price: `tcount_floor` ties the T-count to the accuracy, and `tcount_le_ppm_magic` makes the
    PPM side pay out of the SHARED counter `Resource.countMagicT` (`Resource/PPMCount.lean:63`).
    `no_free_lunch` and `round1_absurd_instance_excluded` prove the absurd instance
    (`eps = 10⁻¹⁰⁰`, `tcount = 0`, `ppm = []`) is EXCLUDED.
  * **§3 — theorems that CONSUME the structure.**  `mixed_realization_error_le` (over an ABSTRACT
    `List RotN`): free rungs realized exactly contribute ZERO error, priced rungs contribute at
    most `ε` each, so the whole realization is within `(deepCount rs) · ε` of the exact rotation
    product.  `exact_rotation_ladder_price` (over a list of `SynthesisPrice`s): error
    `≤ (#rungs)·ε`, total T-count = the sum of the per-rung costs and paid out of the compiled
    PPM's magic budget, PPM magic is CCZ-free (T-only), and every rung meets the Ross–Selinger
    floor.  `deepCount_iqftRungRots` counts the priced rungs of an `m`-wire inverse QFT: exactly
    `m − 2` of the `m − 1` rung distances.
  * **§4 — non-degenerate inhabitation** at a GENUINELY DEEP target (`π/16`, depth 4, provably not
    an `RAngle` value), at `ε = 1/2 < 1` so the floor BITES (`tcount ≥ 1`), plus an
    ancilla-carrying instance at width 2 with a width-1 target.

  ## ⚠⚠ HONEST SCOPE — read before citing anything here

  * **`tcount_floor` is a DECLARATION DISCIPLINE, not a proved lower bound on real synthesis.**
    It is a contract field asserting `2^(−tcount) ≤ eps`, equivalently `rsFloor eps ≤ tcount` with
    `rsFloor e = log₂(1/e)` (`tcount_floor_iff_rsFloor`) — the information-theoretic direction of
    Ross–Selinger and a MONOTONE function of `log₂(1/ε)` (`rsFloor_antitone`).  This repo does NOT
    prove that Clifford+T synthesis needs `Θ(log(1/ε))` T gates; no such counting theorem exists
    here.  Consequence: the contract cannot express `eps = 0`; an exactly-representable target
    must enter with `eps = 2^(−tcount)` and TRUE error `0`.  That is a conservatism, not
    unsoundness — no legitimate realizer is rejected, it merely may not ADVERTISE an accuracy its
    T-count does not pay for.
  * **`CliffordTToPPMProgContract` is STRUCTURAL, and this module proves it.**  Its two fields are
    `wf` and `countMagicCCZ = 0`, NOT a denotational equality between the `PPMProg` and the
    `BaseUCom`.  `oneTCompiler_is_semantically_blind` exhibits a contract instance that maps EVERY
    circuit at EVERY width to the SAME one-T program and still discharges both fields.  So
    "realized by a T-only `PPMProg`" here means exactly *the supplied compiler's output is
    well-formed and consumes no CCZ magic*.  It does NOT mean the `PPMProg` implements the
    rotation.  That field arrives with the Phase-D semantics bridge, exactly as
    `AQFTCliffordTBoundary`'s own docstring defers it.
  * **The §4 witnesses use that blind compiler and a CRUDE realizer.**  `SKIP` approximating
    `π/16` to `1/2` is a real, proved operator-norm bound — but it is a terrible synthesizer.  The
    witnesses establish that the repaired fields are JOINTLY SATISFIABLE at a deep target with a
    positive, sub-unit accuracy; they do NOT exhibit a real Ross–Selinger synthesizer.  Building
    one is the actual synthesis work, which this repo does not do.
  * **The ideal object is a rotation-layer PRODUCT, not `uc_eval (QFTinv m)`.**  §3 compares a
    list of realizations against `RotN.denoteSeq`, the rotation layer's own composition
    (`Descent/RotN.lean:138`).  Welding `denoteSeq` to `uc_eval (BaseUCom.QFTinv m)` — the
    Hadamards, the bit-reversal SWAPs, and the MSB/LSB frame — is a DIFFERENT module's job and is
    not done here.  `iqftRungRots` is the local rung-DISTANCE list in the convention of
    `AngleDepth.iqftRungAngles` (`AngleDepth.lean:505`); it is NOT a claim to be the assembled
    inverse QFT.  Every §3 theorem is stated over an abstract `List RotN` precisely so that it
    applies verbatim to the crux module's `exactIQFTRots m` when that lands.
  * **The dichotomy's negative half is SINGLE-rotation**, inherited verbatim from `Prims`' own
    honest scope (`Prims.lean:849-854`): `priced_iff_depth_ge_four` says no ONE `Rot` of the
    existing IR equals a depth-`≥ 4` rotation and no ONE `RAngle` denotes its angle.  It does NOT
    say that no SEQUENCE of `RAngle` rotations approximates it — that is exactly what synthesis
    does, and it is what §2 prices.  Do not cite it as an impossibility result.
  * **`deepCount` is a rung COUNT, not a T-count.**  `Resource.countPi8`
    (`Resource/RotationCount.lean:46`) IS the T-count of the four-angle IR because that alphabet
    is a finite enum; that identity does not survive to `RAngleN` and is not claimed.
    `depth_three_is_a_T` records the flip side: a "free" depth-3 rung still consumes one T state.
    Free means NO SYNTHESIS, not NO MAGIC.
  * **Sibling module.**  `Descent/SynthesisObligation.lean` prices the OTHER side of the same
    boundary: `controlled_Rz`-parameterised `BaseUCom` ladder rungs, welded to
    `AQFTCompile.compileLadder`.  This module prices ROTATION-LAYER (`RotN`) targets against
    `RotN.denote`.  The two are complementary, not duplicates; that module is under concurrent
    ownership and is deliberately NOT imported here, so the arithmetic of the accuracy floor is
    restated (its `zip_map_norm_sum_le` is the `p = fun _ => true` case of this module's strictly
    more general `zip_map_norm_sum_le_countP`, which also carries the free/exact class).
  * **This module is not in `FormalRV.lean`.**  It is a leaf that no other module imports yet; its
    author was scoped to exactly one file and must not edit the build root.  Its two `FormalRV`
    prerequisites `Descent/AngleDepth.lean` and `Descent/RotN.lean` are themselves leaves outside
    the default build.

  No `sorry`, no `axiom`, no `native_decide`, no `admit`.  The contracts are `structure`s; every
  theorem that mentions one is conditional on a supplied instance.
-/
import FormalRV.Descent.RotN
import FormalRV.Descent.UnitaryNorm
import FormalRV.Resource.RotationCount
import FormalRV.PPM.Semantics.PPMDenote
import FormalRV.PPM.Gadgets.QFT.AQFTCliffordTBoundary
import Mathlib.Analysis.SpecialFunctions.Log.Base
import FormalRV.Verifier.ProofGate

namespace FormalRV.Descent.DepthPrice

open FormalRV.PauliRotation
open FormalRV.PPM.Prog
open FormalRV.Framework
open FormalRV.Framework.CliffordTRotations
open FormalRV.PPM.Gadgets.QFTPPM
open FormalRV.Descent.AngleDepth
open FormalRV.Descent.RotN
open Matrix
open scoped Matrix.Norms.L2Operator

/-! ## §0. THE ROTATION LAYER IS UNITARY.

`Descent/UnitaryNorm.lean` closed the `‖·‖ ≤ 1` side condition of `Approx.prod_dist_le` for
CIRCUITS (`norm_uc_eval_le_one`, from `uc_eval_unitary_of_wellTyped`).  The ROTATION side had no
counterpart: `rotOf θ M` is unitary only because `M` is a Hermitian involution, and while
`axisMat_mul_self` (`PauliRotation/Semantics/Core.lean:165`) gave the involution, nothing gave
the Hermiticity.  This section supplies it and nothing else — the rotation ALGEBRA
(`rotOf_mul_same` / `rotOf_cancel` / `rotOf_comm`) is consumed verbatim, never reproved. -/

/-- Conjugate-transpose distributes over a Kronecker product of complex matrices. -/
theorem kroneckerMap_conjTranspose {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    (Matrix.kroneckerMap (· * ·) A B)ᴴ = Matrix.kroneckerMap (· * ·) Aᴴ Bᴴ := by
  ext i j
  simp [Matrix.kroneckerMap, Matrix.conjTranspose_apply]

/-- **The dense Pauli-assignment matrix is Hermitian.**  Same Kronecker induction as the existing
`opsMat_mul_self` (`PauliRotation/Semantics/Core.lean:146`), with the single-qubit fact reused
from `PPM/Semantics/PPMDenote.lean:73 pauli_conjTranspose`. -/
theorem opsMat_conjTranspose (n : Nat) (f : Nat → FormalRV.BQCode.Pauli) :
    (opsMat n f)ᴴ = opsMat n f := by
  induction n generalizing f with
  | zero => exact Matrix.conjTranspose_one
  | succ n ih =>
      show (Matrix.reindex finProdFinEquiv finProdFinEquiv
              (Matrix.kroneckerMap (· * · : ℂ → ℂ → ℂ)
                (opsMat n (fun i => f (i + 1))) (f 0).toMatrix))ᴴ = _
      rw [Matrix.reindex_apply, Matrix.conjTranspose_submatrix, kroneckerMap_conjTranspose, ih,
        FormalRV.PPM.Semantics.PPMDenote.pauli_conjTranspose]
      rfl

/-- **The rotation axis is Hermitian** — the missing half of "axes are Hermitian involutions". -/
theorem axisMat_conjTranspose (n : Nat) (P : PauliProduct) :
    (axisMat n P)ᴴ = axisMat n P :=
  opsMat_conjTranspose n (kindFn P)

/-- `(e^{−iθM})ᴴ = e^{+iθM}` for Hermitian `M`, at an ARBITRARY real angle — no depth restriction
anywhere, which is exactly why the depth-parametric alphabet inherits unitarity for free. -/
theorem rotOf_conjTranspose {m : Type*} [Fintype m] [DecidableEq m]
    (θ : ℝ) (M : Matrix m m ℂ) (hH : Mᴴ = M) :
    (rotOf θ M)ᴴ = rotOf (-θ) M := by
  have hc : star ((Real.cos θ : ℝ) : ℂ) = ((Real.cos θ : ℝ) : ℂ) := Complex.conj_ofReal _
  have hs : star (((Real.sin θ : ℝ) : ℂ) * Complex.I)
      = -(((Real.sin θ : ℝ) : ℂ) * Complex.I) := by
    rw [star_mul', show star (Complex.I) = -Complex.I from Complex.conj_I,
      show star ((Real.sin θ : ℝ) : ℂ) = ((Real.sin θ : ℝ) : ℂ) from Complex.conj_ofReal _]
    ring
  unfold rotOf
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, hH, Real.cos_neg, Real.sin_neg, hc, hs, Complex.ofReal_neg]
  module

/-- **★ A Pauli rotation about a Hermitian involution is UNITARY, at every real angle.**  The
inverse is the angle-flipped rotation, by the existing `rotOf_mul_same`
(`PauliRotation/Semantics/Core.lean:78`). -/
theorem rotOf_unitary {m : Type*} [Fintype m] [DecidableEq m]
    (θ : ℝ) (M : Matrix m m ℂ) (hH : Mᴴ = M) (hM : M * M = 1) :
    (rotOf θ M)ᴴ * rotOf θ M = 1 := by
  rw [rotOf_conjTranspose θ M hH, rotOf_mul_same hM, neg_add_cancel, rotOf_zero]

theorem norm_rotOf_le_one {m : Type*} [Fintype m] [DecidableEq m]
    (θ : ℝ) (M : Matrix m m ℂ) (hH : Mᴴ = M) (hM : M * M = 1) :
    ‖rotOf θ M‖ ≤ 1 :=
  FormalRV.Descent.UnitaryNorm.norm_le_one_of_unitary _ (rotOf_unitary θ M hH hM)

theorem norm_axisMat_le_one (n : Nat) (P : PauliProduct) : ‖axisMat n P‖ ≤ 1 :=
  FormalRV.Descent.UnitaryNorm.norm_le_one_of_unitary _
    (by rw [axisMat_conjTranspose]; exact axisMat_mul_self n P)

/-- **★★ THE `hV` SIDE CONDITION OF `Approx.prod_dist_le`, DISCHARGED FOR THE ROTATION LAYER.**
Every depth-parametric rotation, at every depth and every width, is a contraction. -/
theorem norm_denote_le_one (n : Nat) (r : RotN) : ‖denote n r‖ ≤ 1 :=
  norm_rotOf_le_one _ _ (axisMat_conjTranspose n r.axis) (axisMat_mul_self n r.axis)

/-- **How far the IDENTITY is from a rotation.**  The elementary bound the §4 witness needs; kept
general in `θ` and in the axis so it is reusable by any "drop a small rotation" argument. -/
theorem norm_one_sub_rotOf_le {m : Type*} [Fintype m] [DecidableEq m]
    (θ : ℝ) (M : Matrix m m ℂ) (hM : ‖M‖ ≤ 1) :
    ‖(1 : Matrix m m ℂ) - rotOf θ M‖ ≤ (1 - Real.cos θ) + |Real.sin θ| := by
  have hsplit : (1 : Matrix m m ℂ) - rotOf θ M
      = ((1 - Real.cos θ : ℝ) : ℂ) • (1 : Matrix m m ℂ)
        + (((Real.sin θ : ℝ) : ℂ) * Complex.I) • M := by
    unfold rotOf
    push_cast
    module
  have hone : ‖(1 : Matrix m m ℂ)‖ ≤ 1 := FormalRV.Descent.UnitaryNorm.norm_one_le_one
  have h1 : ‖((1 - Real.cos θ : ℝ) : ℂ) • (1 : Matrix m m ℂ)‖ ≤ (1 - Real.cos θ) := by
    refine le_trans (norm_smul_le _ _) ?_
    have : ‖((1 - Real.cos θ : ℝ) : ℂ)‖ = |1 - Real.cos θ| := Complex.norm_real _
    rw [this, abs_of_nonneg (by linarith [Real.cos_le_one θ])]
    nlinarith [Real.cos_le_one θ, norm_nonneg (1 : Matrix m m ℂ)]
  have h2 : ‖(((Real.sin θ : ℝ) : ℂ) * Complex.I) • M‖ ≤ |Real.sin θ| := by
    refine le_trans (norm_smul_le _ _) ?_
    have : ‖(((Real.sin θ : ℝ) : ℂ) * Complex.I)‖ = |Real.sin θ| := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    rw [this]
    nlinarith [abs_nonneg (Real.sin θ), norm_nonneg M]
  rw [hsplit]
  exact le_trans (norm_add_le _ _) (add_le_add h1 h2)

/-! ## §1. THE DEPTH DICHOTOMY — the exact boundary between "free" and "priced". -/

/-- **The FREE half.**  A depth-parametric rotation is realizable by a SINGLE rotation of the
existing four-angle IR — syntactically (`ofRot s = r`) AND semantically at EVERY width — exactly
when its depth is at most 3.  Constructive in both directions: `≤ 3` produces the actual `Rot`
via `RotN.toRot?`, and a produced `Rot` forces `≤ 3` via `ofRAngle_exp_le_three`. -/
theorem free_iff_depth_le_three (r : RotN) :
    (∃ s : Rot, ofRot s = r ∧ ∀ n : Nat, Rot.denote n s = denote n r) ↔ r.angle.exp ≤ 3 := by
  constructor
  · rintro ⟨s, hs, -⟩
    have h : (ofRAngle s.angle).exp = r.angle.exp := congrArg (fun x => x.angle.exp) hs
    have := ofRAngle_exp_le_three s.angle
    omega
  · intro h
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp ((RotN.toRot?_isSome_iff r).mpr h)
    exact ⟨s, ofRot_toRot? hs, fun n => denote_toRot? hs n⟩

/-- **The PRICED half.**  A depth-parametric rotation has NO `Rot` preimage and NO `RAngle`
denoting its angle exactly when its depth is at least 4.  The angle obstruction is
`Prims.RAngle_representable_iff` (`Descent/Prims.lean:811`) read through
`AngleDepth.RAngleN_not_representable`; nothing is reproved.

⚠ SINGLE-rotation statement.  It does not rule out a SEQUENCE of `RAngle` rotations approximating
the target — that is what synthesis does, and §2 is where it gets priced. -/
theorem priced_iff_depth_ge_four (r : RotN) :
    ((∀ s : Rot, ofRot s ≠ r) ∧ (∀ a : RAngle, a.val ≠ r.angle.val)) ↔ 4 ≤ r.angle.exp := by
  constructor
  · rintro ⟨h1, -⟩
    by_contra hc
    obtain ⟨s, hs, -⟩ := (free_iff_depth_le_three r).mpr (by omega)
    exact h1 s hs
  · intro h
    refine ⟨fun s hs => ?_, fun a => RAngleN_not_representable h a⟩
    have h2 : (ofRAngle s.angle).exp = r.angle.exp := congrArg (fun x => x.angle.exp) hs
    have h3 := ofRAngle_exp_le_three s.angle
    omega

/-- **★★★ THE DICHOTOMY, IN ONE THEOREM.**  Depth `≤ 3` ⇔ directly realizable in the existing
T-only rotation IR (same matrix, every width); depth `≥ 4` ⇔ outside it (no preimage, no angle).
There is no third case: this IS the boundary between what costs nothing and what must be bought
from a `SynthesisPrice`. -/
theorem depth_dichotomy (r : RotN) :
    ((∃ s : Rot, ofRot s = r ∧ ∀ n : Nat, Rot.denote n s = denote n r) ↔ r.angle.exp ≤ 3)
      ∧ (((∀ s : Rot, ofRot s ≠ r) ∧ (∀ a : RAngle, a.val ≠ r.angle.val)) ↔ 4 ≤ r.angle.exp) :=
  ⟨free_iff_depth_le_three r, priced_iff_depth_ge_four r⟩

/-- The decidable classifier: does this rotation need a synthesis price? -/
def isDeep (r : RotN) : Bool := decide (4 ≤ r.angle.exp)

/-- **The Bool oracle is not a restatement of its own input.**  `isDeep` decides the REAL-VALUED
question of `priced_iff_depth_ge_four`, so the `#guard`s of §4.1 test the boundary and not a
tautology. -/
theorem isDeep_iff (r : RotN) :
    isDeep r = true ↔ ((∀ s : Rot, ofRot s ≠ r) ∧ (∀ a : RAngle, a.val ≠ r.angle.val)) := by
  rw [isDeep, decide_eq_true_eq, priced_iff_depth_ge_four]

/-- The negative control at the adjacent band: `isDeep = false` decides the FREE half. -/
theorem not_isDeep_iff (r : RotN) :
    isDeep r = false ↔ (∃ s : Rot, ofRot s = r ∧ ∀ n : Nat, Rot.denote n s = denote n r) := by
  rw [free_iff_depth_le_three, isDeep, decide_eq_false_iff_not]
  omega

/-- **How many rungs must be bought.**  A rung count, deliberately NOT a T-count. -/
def deepCount (rs : List RotN) : Nat := rs.countP isDeep

theorem deepCount_reverse (rs : List RotN) : deepCount rs.reverse = deepCount rs :=
  List.countP_reverse

theorem deepCount_le_length (rs : List RotN) : deepCount rs ≤ rs.length :=
  List.countP_le_length

/-- **"FREE" MEANS NO SYNTHESIS, NOT NO MAGIC.**  The deepest rung the existing IR represents is
`π/8`, i.e. `RAngle.piEighth` — which `Resource.countPi8` (`Resource/RotationCount.lean:46`), the
shared T-counter of that IR, charges as one T state.  Stated so that "depth ≤ 3 is free" is never
misread as "depth ≤ 3 is costless". -/
theorem depth_three_is_a_T (r : RotN) (h : r.angle.exp = 3) :
    ∃ s : Rot, ofRot s = r ∧ s.angle = RAngle.piEighth ∧
      FormalRV.Resource.countPi8 [[s]] = 1 := by
  have hr : r.angle = ⟨3⟩ := by rw [← h]
  have hs : RotN.toRot? r = some ⟨r.neg, RAngle.piEighth, r.axis⟩ := by
    unfold RotN.toRot?; rw [hr]; rfl
  exact ⟨_, ofRot_toRot? hs, rfl, rfl⟩

/-! ## §2. THE SYNTHESIS PRICE. -/

/-- **★★★ THE PRICE OF ONE ROTATION.**

A `SynthesisPrice C w` says: *at width `w`, this Clifford+T circuit realizes this depth-parametric
rotation to within `eps` in the operator norm, and it costs `tcount` T states, which the supplied
PPM compiler `C` actually charges.*

Field by field, and why each one is there:

* `target` / `target_fits` — the rotation-layer object being bought, and the requirement that its
  Pauli support fits in `w`.  Without `target_fits` a factor addressed above `w` would be silently
  dropped by `axisMat` (`kindFn` returns `I` off-support), which would let a price be declared for
  a target the accuracy field never sees.
* `synth` / `synth_wt` / `synth_cliffordT` — the realizer.  **ANCILLA-ASSISTED SYNTHESIS IS
  ALLOWED**: `w` is a parameter, only `target.width ≤ w` is required, and `synth` may act on ALL
  `w` wires (`synthesisPrice_with_ancilla` exhibits a width-2 instance with a width-1 target).
  Because the accuracy field compares FULL-WIDTH operators, an ancilla-using realizer must return
  its ancillas to their initial state — which is what ancilla-assisted synthesis means.  Ancillas
  prepared outside the `w` wires are not supported.
* `eps` / `eps_pos` / `synth_accurate` — the declared accuracy, stated against the LITERAL
  rotation-layer denotation `RotN.denote w target` (`Descent/RotN.lean:132`), so no angle
  convention can be misread: the number being realized is `rotOf (RotN.theta target)`, full stop.
* `tcount` / `tcount_floor` — **NO FREE LUNCH.**  `2^(−tcount) ≤ eps`, equivalently
  `rsFloor eps ≤ tcount` with `rsFloor e = log₂(1/e)` (`tcount_floor_iff_rsFloor`), a monotone
  function of `log₂(1/ε)` (`rsFloor_antitone`).  See the header: this is a declaration discipline
  in the Ross–Selinger direction, NOT a proved synthesis lower bound.
* `tcount_le_ppm_magic` — **THE PPM SIDE IS NOT FREE EITHER.**  The declared T-count must be paid
  out of the magic budget of the compiler's ACTUAL output, measured by the repo's shared counter
  `Resource.countMagicT` (`Resource/PPMCount.lean:63`).  No paper-local counter is introduced.

`C : CliffordTToPPMProgContract` (`PPM/Gadgets/QFT/AQFTCliffordTBoundary.lean:57`) is a PARAMETER,
not a field: that is what stops the PPM side from being an unconstrained free choice.  It is a
`structure`, never an `axiom`. -/
structure SynthesisPrice (C : CliffordTToPPMProgContract) (w : Nat) where
  /-- The rotation-layer target being priced. -/
  target : RotN
  /-- Its Pauli support fits in the declared width; the remaining wires are ancillas. -/
  target_fits : target.width ≤ w
  /-- The Clifford+T realizer.  May use all `w` wires (ancilla-assisted synthesis). -/
  synth : BaseUCom w
  synth_wt : UCom.WellTyped w synth
  synth_cliffordT : IsCliffordT synth
  /-- The declared accuracy. -/
  eps : ℝ
  eps_pos : 0 < eps
  /-- The accuracy, against the LITERAL rotation-layer denotation of `target` at width `w`. -/
  synth_accurate : ‖(uc_eval synth : Square w) - denote w target‖ ≤ eps
  /-- The declared T-count. -/
  tcount : Nat
  /-- **NO FREE LUNCH (a).** `2^(−tcount) ≤ eps` — accuracy must be paid for in T states. -/
  tcount_floor : 1 / (2 : ℝ) ^ tcount ≤ eps
  /-- **NO FREE LUNCH (b).** The T-count is charged against the compiler's ACTUAL magic budget. -/
  tcount_le_ppm_magic : tcount ≤ FormalRV.Resource.countMagicT (C.compile synth)

/-- The Ross–Selinger floor, as a function of the accuracy: `log₂(1/ε)`. -/
noncomputable def rsFloor (e : ℝ) : ℝ := Real.logb 2 (1 / e)

/-- **The floor is MONOTONE in the accuracy** — asking for a tighter `ε` never lowers the price.
This is the "monotone function of `log₂(1/ε)`" the price is required to dominate. -/
theorem rsFloor_antitone {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : rsFloor b ≤ rsFloor a := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  unfold rsFloor
  exact Real.logb_le_logb_of_le (by norm_num) (by positivity)
    (one_div_le_one_div_of_le ha hab)

/-- **The elementary field and the logarithmic phrasing are the SAME requirement.**  Proved so
that an instance builder can discharge `tcount_floor` by `norm_num` while a reader may cite the
Ross–Selinger form. -/
theorem tcount_floor_iff_rsFloor {e : ℝ} (he : 0 < e) (t : Nat) :
    1 / (2 : ℝ) ^ t ≤ e ↔ rsFloor e ≤ (t : ℝ) := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
  have hlogpow : Real.logb 2 ((2 : ℝ) ^ t) = (t : ℝ) := by
    rw [Real.logb_pow, Real.logb_self_eq_one] <;> norm_num
  unfold rsFloor
  constructor
  · intro h
    have h1 : 1 / e ≤ (2 : ℝ) ^ t := by
      rw [div_le_iff₀ he]
      rw [div_le_iff₀ hpow] at h
      linarith
    calc Real.logb 2 (1 / e) ≤ Real.logb 2 ((2 : ℝ) ^ t) :=
          Real.logb_le_logb_of_le (by norm_num) (one_div_pos.mpr he) h1
      _ = (t : ℝ) := hlogpow
  · intro h
    have h3 : Real.logb 2 (1 / e) ≤ Real.logb 2 ((2 : ℝ) ^ t) := by rw [hlogpow]; exact h
    rw [Real.logb_le_logb (by norm_num) (by positivity) (by positivity)] at h3
    rw [div_le_iff₀ hpow]
    rw [div_le_iff₀ he] at h3
    linarith

/-- Every price meets the Ross–Selinger floor. -/
theorem SynthesisPrice.tcount_ge_rsFloor {C : CliffordTToPPMProgContract} {w : Nat}
    (P : SynthesisPrice C w) : rsFloor P.eps ≤ (P.tcount : ℝ) :=
  (tcount_floor_iff_rsFloor P.eps_pos P.tcount).mp P.tcount_floor

/-- **★★★ NO FREE LUNCH.**  Zero T gates forces `eps ≥ 1` — an accuracy so poor it says nothing
(two unitaries are always within `2` in the operator norm).  This is the theorem that makes
`SynthesisPrice` a price rather than a decoration. -/
theorem SynthesisPrice.no_free_lunch {C : CliffordTToPPMProgContract} {w : Nat}
    (P : SynthesisPrice C w) (h : P.tcount = 0) : 1 ≤ P.eps := by
  have hf := P.tcount_floor
  rw [h] at hf
  simpa using hf

/-- The quantitative form, uniform in `k` and free of numerics: accuracy better than `2^(−k)`
strictly costs more than `k` T gates. -/
theorem SynthesisPrice.tcount_gt_of_eps_lt {C : CliffordTToPPMProgContract} {w : Nat}
    (P : SynthesisPrice C w) (k : Nat) (h : P.eps < 1 / (2 : ℝ) ^ k) : k < P.tcount := by
  by_contra hc
  have h1 : (1 : ℝ) / 2 ^ k ≤ 1 / 2 ^ P.tcount :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  have := P.tcount_floor
  linarith

/-- **★★★ THE ABSURD INSTANCE IS EXCLUDED.**  "Arbitrarily accurate synthesis at zero cost with an
empty PPM program" — `eps = 10⁻¹⁰⁰`, `ppm = []` — does not satisfy the fields.  An empty program
has no magic, so `tcount_le_ppm_magic` forces `tcount = 0`, and then `no_free_lunch` forces
`eps ≥ 1`. -/
theorem SynthesisPrice.round1_absurd_instance_excluded {C : CliffordTToPPMProgContract} {w : Nat}
    (P : SynthesisPrice C w) : ¬ (P.eps ≤ 1 / 10 ^ 100 ∧ C.compile P.synth = []) := by
  rintro ⟨heps, hppm⟩
  have h0 : P.tcount = 0 := by
    have h2 := P.tcount_le_ppm_magic
    rw [hppm] at h2
    simpa [FormalRV.Resource.countMagicT] using h2
  have h1 := P.no_free_lunch h0
  have h2 : (1 : ℝ) / 10 ^ 100 < 1 := by
    rw [div_lt_one (by positivity)]
    exact one_lt_pow₀ (by norm_num) (by norm_num)
  linarith

/-! ## §3. THEOREMS THAT CONSUME THE PRICE.

A contract nobody takes as a hypothesis is decorative.  Everything below either consumes a
`SynthesisPrice` or consumes the §1 dichotomy that decides which rungs need one. -/

/-- `denoteSeq` IS a `List.prod` over the reversed list — the shape `Approx.prod_dist_le`
consumes.  (`denoteSeq` puts later rotations on the LEFT, `Descent/RotN.lean:138`.) -/
theorem denoteSeq_eq_prod_reverse (n : Nat) (rs : List RotN) :
    denoteSeq n rs = (rs.reverse.map (denote n)).prod := by
  induction rs with
  | nil => simp [denoteSeq]
  | cons r t ih =>
      rw [denoteSeq_cons, ih, List.reverse_cons, List.map_append, List.prod_append]
      simp

/-- **The termwise sum bound with a FREE/PRICED split.**  Positions where the classifier `p` says
`false` must agree EXACTLY and contribute nothing; positions where it says `true` contribute at
most `eps`.  The total is therefore `(countP p) · eps`, not `(length) · eps`.

Stated for an arbitrary index type and arbitrary Bool classifier, so it serves both §3 consumers
and any future gate-replacement compiler.  Note there is no `0 ≤ eps` hypothesis: it is not
needed, since a `false` position contributes exactly `0` and a `true` position's own bound forces
`eps ≥ 0`. -/
theorem zip_map_norm_sum_le_countP {α : Type*} {n : ℕ} (p : α → Bool)
    (f g : α → Matrix (Fin n) (Fin n) ℂ) (eps : ℝ) :
    ∀ L : List α,
      (∀ a ∈ L, p a = false → f a = g a) →
      (∀ a ∈ L, p a = true → ‖f a - g a‖ ≤ eps) →
      (((L.map f).zip (L.map g)).map (fun q => ‖q.1 - q.2‖)).sum ≤ (L.countP p : ℝ) * eps := by
  intro L
  induction L with
  | nil => intro _ _; simp
  | cons a t ih =>
      intro hfree hdeep
      have hhead : ‖f a - g a‖ ≤ (if p a then (1 : ℝ) else 0) * eps := by
        cases hp : p a with
        | false =>
            rw [hfree a List.mem_cons_self hp, sub_self, norm_zero]
            simp
        | true => simpa using hdeep a List.mem_cons_self hp
      have htail := ih (fun x hx => hfree x (List.mem_cons_of_mem _ hx))
        (fun x hx => hdeep x (List.mem_cons_of_mem _ hx))
      have hcount : ((a :: t).countP p : ℝ)
          = (if p a then (1 : ℝ) else 0) + (t.countP p : ℝ) := by
        rw [List.countP_cons]
        cases hp : p a
        · simp
        · push_cast; ring
      simp only [List.map_cons, List.zip_cons_cons, List.sum_cons]
      rw [hcount, add_mul]
      linarith

/-- The T-only realization of a rotation list, composed in `denoteSeq` order. -/
noncomputable def realizedProd {w : Nat} (real : RotN → BaseUCom w) (rs : List RotN) : Square w :=
  (rs.reverse.map (fun r => (uc_eval (real r) : Square w))).prod

/-- **★★ THE MIXED LADDER BOUND — the theorem the dichotomy is FOR.**

Give a realization of every rung of an arbitrary `rs : List RotN` such that

* every FREE rung (depth `≤ 3`, so `depth_dichotomy` says it lives in the T-only IR already) is
  realized EXACTLY, and
* every PRICED rung (depth `≥ 4`) is realized to within `eps`,

then the whole realization is within `(deepCount rs) · eps` of the EXACT rotation-layer product.
Free rungs contribute ZERO — the error is charged per SYNTHESIZED rung, not per rung.

Telescoping is `Approx.prod_dist_le` (`Descent/ApproxError.lean:46`); the circuit-side norm side
conditions are `UnitaryNorm.norm_uc_eval_le_one` (`Descent/UnitaryNorm.lean:95`) and the
rotation-side ones are §0's `norm_denote_le_one`.  No norm hypothesis is assumed.

`rs` is ABSTRACT on purpose: instantiate it with the crux module's `exactIQFTRots m` when that
module lands, and this becomes the exact inverse QFT's synthesis bound unchanged. -/
theorem mixed_realization_error_le {w : Nat} (rs : List RotN) (real : RotN → BaseUCom w)
    (eps : ℝ)
    (hwt : ∀ r ∈ rs, UCom.WellTyped w (real r))
    (hfree : ∀ r ∈ rs, r.angle.exp ≤ 3 → (uc_eval (real r) : Square w) = denote w r)
    (hdeep : ∀ r ∈ rs, 4 ≤ r.angle.exp → ‖(uc_eval (real r) : Square w) - denote w r‖ ≤ eps) :
    ‖realizedProd real rs - denoteSeq w rs‖ ≤ (deepCount rs : ℝ) * eps := by
  have hmem : ∀ r ∈ rs.reverse, r ∈ rs := by intro r hr; simpa using hr
  rw [denoteSeq_eq_prod_reverse, realizedProd]
  refine le_trans (FormalRV.Descent.Approx.prod_dist_le
      FormalRV.Descent.UnitaryNorm.norm_one_le_one _ _ (by simp) ?_ ?_) ?_
  · intro U hU
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hU
    exact FormalRV.Descent.UnitaryNorm.norm_uc_eval_le_one _ (hwt r (hmem r hr))
  · intro V hV
    obtain ⟨r, _, rfl⟩ := List.mem_map.1 hV
    exact norm_denote_le_one w r
  · have hb := zip_map_norm_sum_le_countP isDeep
      (fun r => (uc_eval (real r) : Square w)) (fun r => denote w r) eps rs.reverse
      (fun r hr hp => hfree r (hmem r hr) (by simp [isDeep] at hp; omega))
      (fun r hr hp => hdeep r (hmem r hr) (by simpa [isDeep] using hp))
    rw [show rs.reverse.countP isDeep = deepCount rs from deepCount_reverse rs] at hb
    exact hb

/-! ### §3.1 The price-consuming capstone. -/

/-- The composed action of a list of priced realizers, in `denoteSeq` order. -/
noncomputable def synthProd {C : CliffordTToPPMProgContract} {w : Nat}
    (L : List (SynthesisPrice C w)) : Square w :=
  (L.reverse.map (fun P => (uc_eval P.synth : Square w))).prod

/-- **The total T-count IS the sum of the per-rung costs** — by definition, so that the capstone's
clause about it is checkable by eye. -/
def totalTCount {C : CliffordTToPPMProgContract} {w : Nat}
    (L : List (SynthesisPrice C w)) : Nat := (L.map (fun P => P.tcount)).sum

/-- The concatenated PPM realization of the whole priced ladder. -/
noncomputable def ppmAll {C : CliffordTToPPMProgContract} {w : Nat}
    (L : List (SynthesisPrice C w)) : PPMProg :=
  (L.map (fun P => C.compile P.synth)).flatten

/-- **★ THE T-BILL IS PAID.**  The summed per-rung T-counts are charged against the magic budget
of the compiled program, via the shared counter's own composition law
`Resource.countMagicT_append` (`Resource/PPMCount.lean:94`). -/
theorem totalTCount_le_ppmAll_magicT {C : CliffordTToPPMProgContract} {w : Nat}
    (L : List (SynthesisPrice C w)) :
    totalTCount L ≤ FormalRV.Resource.countMagicT (ppmAll L) := by
  induction L with
  | nil => simp [totalTCount, ppmAll, FormalRV.Resource.countMagicT]
  | cons P t ih =>
      have hflat : ppmAll (P :: t) = C.compile P.synth ++ ppmAll t := by
        simp [ppmAll]
      rw [hflat, FormalRV.Resource.countMagicT_append]
      have h1 := P.tcount_le_ppm_magic
      have h2 : totalTCount (P :: t) = P.tcount + totalTCount t := by
        simp [totalTCount]
      omega

/-- **The whole priced ladder's magic is T-ONLY** — no CCZ states, from
`CliffordTToPPMProgContract.compile_tOnly`.  ⚠ This is the STRUCTURAL content of the contract; see
`oneTCompiler_is_semantically_blind` for what it does NOT say. -/
theorem ppmAll_tOnly {C : CliffordTToPPMProgContract} {w : Nat}
    (L : List (SynthesisPrice C w)) :
    FormalRV.Resource.countMagicCCZ (ppmAll L) = 0 := by
  induction L with
  | nil => simp [ppmAll, FormalRV.Resource.countMagicCCZ]
  | cons P t ih =>
      have hflat : ppmAll (P :: t) = C.compile P.synth ++ ppmAll t := by
        simp [ppmAll]
      rw [hflat, FormalRV.Resource.countMagicCCZ_append, ih,
        C.compile_tOnly _ P.synth_cliffordT]

/-- The assembled priced realization is within `(#rungs) · eps` of the EXACT rotation-layer
product of the priced targets. -/
theorem priced_ladder_error_le {C : CliffordTToPPMProgContract} {w : Nat}
    (L : List (SynthesisPrice C w)) (eps : ℝ)
    (heps : ∀ P ∈ L, P.eps ≤ eps) :
    ‖synthProd L - denoteSeq w (L.map (fun P => P.target))‖ ≤ (L.length : ℝ) * eps := by
  have hmem : ∀ P ∈ L.reverse, P ∈ L := by intro P hP; simpa using hP
  have hden : denoteSeq w (L.map (fun P => P.target))
      = (L.reverse.map (fun P => denote w P.target)).prod := by
    rw [denoteSeq_eq_prod_reverse, ← List.map_reverse, List.map_map]
    rfl
  rw [hden, synthProd]
  refine le_trans (FormalRV.Descent.Approx.prod_dist_le
      FormalRV.Descent.UnitaryNorm.norm_one_le_one _ _ (by simp) ?_ ?_) ?_
  · intro U hU
    obtain ⟨P, _, rfl⟩ := List.mem_map.1 hU
    exact FormalRV.Descent.UnitaryNorm.norm_uc_eval_le_one _ P.synth_wt
  · intro V hV
    obtain ⟨P, _, rfl⟩ := List.mem_map.1 hV
    exact norm_denote_le_one w P.target
  · have hb := zip_map_norm_sum_le_countP (fun _ : SynthesisPrice C w => true)
      (fun P => (uc_eval P.synth : Square w)) (fun P => denote w P.target) eps L.reverse
      (by intro a _ h; simp at h)
      (fun P hP _ => le_trans P.synth_accurate (heps P (hmem P hP)))
    simpa using hb

/-- **★★★ THE CAPSTONE — the theorem that consumes `SynthesisPrice`.**

Given one price per rung, all accurate to `eps`:

1. the assembled realization is within `(#rungs) · eps` of the EXACT rotation-layer product of
   the targets (the ideal side carries NO error term — that is the "expressibility is exact" half);
2. the total T-count is exactly the sum of the per-rung costs;
3. and it is paid out of the compiled PPM program's own `Resource.countMagicT` budget;
4. that PPM program consumes ZERO CCZ magic — T-only;
5. every rung meets the Ross–Selinger floor `log₂(1/ε) ≤ tcount`.

⚠ Read the header's honest scope before citing: the ideal object is `RotN.denoteSeq`, not
`uc_eval (QFTinv m)`; clauses 3–4 are the STRUCTURAL content of `CliffordTToPPMProgContract`, not
a denotational equality between the `PPMProg` and the rotations. -/
theorem exact_rotation_ladder_price {C : CliffordTToPPMProgContract} {w : Nat}
    (L : List (SynthesisPrice C w)) (eps : ℝ)
    (heps : ∀ P ∈ L, P.eps ≤ eps) :
    ‖synthProd L - denoteSeq w (L.map (fun P => P.target))‖ ≤ (L.length : ℝ) * eps
    ∧ totalTCount L = (L.map (fun P => P.tcount)).sum
    ∧ totalTCount L ≤ FormalRV.Resource.countMagicT (ppmAll L)
    ∧ FormalRV.Resource.countMagicCCZ (ppmAll L) = 0
    ∧ (∀ P ∈ L, rsFloor P.eps ≤ (P.tcount : ℝ)) :=
  ⟨priced_ladder_error_le L eps heps, rfl, totalTCount_le_ppmAll_magicT L,
    ppmAll_tOnly L, fun P _ => P.tcount_ge_rsFloor⟩

/-- **★★ THE AGGREGATE BILL.**  A ladder of `k` rungs all bought at accuracy `eps` costs at least
`k · log₂(1/eps)` T states.  This is the sum of the per-rung Ross–Selinger floors, and it is the
quantitative form of "the exact QFT is not a free lunch": driving `eps → 0` drives the T-count up
without bound, linearly in the number of priced rungs.

⚠ Same caveat as `tcount_floor`: this is what the DECLARED prices must satisfy, not a proved lower
bound on what real Clifford+T synthesis costs. -/
theorem length_mul_rsFloor_le_totalTCount {C : CliffordTToPPMProgContract} {w : Nat}
    (L : List (SynthesisPrice C w)) (eps : ℝ) (heps : ∀ P ∈ L, P.eps ≤ eps) :
    (L.length : ℝ) * rsFloor eps ≤ (totalTCount L : ℝ) := by
  induction L with
  | nil => simp [totalTCount]
  | cons P t ih =>
      have h1 : rsFloor eps ≤ (P.tcount : ℝ) :=
        le_trans (rsFloor_antitone P.eps_pos (heps P List.mem_cons_self)) P.tcount_ge_rsFloor
      have h2 := ih (fun Q hQ => heps Q (List.mem_cons_of_mem _ hQ))
      have h3 : ((totalTCount (P :: t) : ℕ) : ℝ) = (P.tcount : ℝ) + (totalTCount t : ℝ) := by
        simp [totalTCount]
      rw [h3, List.length_cons]
      push_cast
      nlinarith [h1, h2, Nat.cast_nonneg (α := ℝ) t.length]

/-! ### §3.2 How many rungs are priced. -/

/-- The rung ROTATIONS of an `m`-wire inverse-QFT phase ladder, one per distance `d ∈ {1,…,m−1}`,
in the convention `AngleDepth.iqftRungAngles` fixes (`Descent/AngleDepth.lean:505`) and with the
axis at each distance supplied by the caller.

⚠ This is a rung LIST, not an assembled inverse QFT: no Hadamards, no bit-reversal SWAPs, no weld
to `uc_eval (BaseUCom.QFTinv m)`.  It exists so that `deepCount` can be computed; the §3 theorems
are all stated over an abstract `List RotN` and apply to the crux module's assembled object. -/
def iqftRungRots (m : Nat) (ax : Nat → PauliProduct) : List RotN :=
  (List.range' 1 (m - 1)).map (fun d => rungRot d (ax d))

theorem deepCount_cons (r : RotN) (rs : List RotN) :
    deepCount (r :: rs) = deepCount rs + (if isDeep r then 1 else 0) := by
  simp [deepCount, List.countP_cons]

/-- A ladder rung needs a price exactly from distance `2` on — the rotation-layer reading of
`Prims.QFTinv_rung_representable_iff` (`Descent/Prims.lean:855`). -/
theorem isDeep_rungRot (d : Nat) (ax : PauliProduct) : isDeep (rungRot d ax) = decide (2 ≤ d) := by
  simp only [isDeep, rungRot, rungAngle, decide_eq_decide]
  omega

theorem deepCount_rungRots_of_two_le (ax : Nat → PauliProduct) :
    ∀ (n s : Nat), 2 ≤ s → deepCount ((List.range' s n).map (fun d => rungRot d (ax d))) = n := by
  intro n
  induction n with
  | zero => intro s _; simp [deepCount]
  | succ k ih =>
      intro s hs
      have hstep : List.range' s (k + 1) = s :: List.range' (s + 1) k := by
        simp [List.range'_succ]
      have hd : isDeep (rungRot s (ax s)) = true := by
        rw [isDeep_rungRot]; simpa using hs
      rw [hstep, List.map_cons, deepCount_cons, ih (s + 1) (by omega), hd]
      simp

/-- **★★ THE SIZE OF THE BILL.**  Of the `m − 1` rung distances of an `m`-wire inverse QFT,
exactly `m − 2` need a `SynthesisPrice`; only the nearest-neighbour rung (`d = 1`, angle `π/8`) is
free.  Combined with `mixed_realization_error_le` the ladder is realizable within `(m−2)·ε`, and
with `length_mul_rsFloor_le_totalTCount` that costs at least `(m−2)·log₂(1/ε)` T states. -/
theorem deepCount_iqftRungRots (m : Nat) (ax : Nat → PauliProduct) (hm : 2 ≤ m) :
    deepCount (iqftRungRots m ax) = m - 2 := by
  unfold iqftRungRots
  have hm1 : m - 1 = (m - 2) + 1 := by omega
  have hstep : List.range' 1 ((m - 2) + 1) = 1 :: List.range' 2 (m - 2) := by
    simp [List.range'_succ]
  have hd : isDeep (rungRot 1 (ax 1)) = false := by
    simp [isDeep_rungRot]
  rw [hm1, hstep, List.map_cons, deepCount_cons,
    deepCount_rungRots_of_two_le ax (m - 2) 2 (by omega), hd]
  simp

/-! ## §4. NON-DEGENERATE INHABITATION, AND THE GUARD BAND.

`#verify_clean` checks axioms, not satisfiability.  This section exhibits an instance at a
GENUINELY DEEP target (`π/16`, depth 4, provably not an `RAngle` value) with `eps = 1/2 < 1`, so
the no-free-lunch floor is load-bearing rather than vacuous. -/

/-- A **resource-only witness compiler**: every circuit, at every width, goes to the same one-T
program.  It exists solely to make the §4 witnesses unconditional; see the next theorem. -/
def oneTCompiler : CliffordTToPPMProgContract where
  compile := fun {_} _ => [.useT 0]
  compile_wf := fun _ _ => by decide
  compile_tOnly := fun _ _ => by decide

theorem oneTCompiler_magicT {dim : Nat} (u : BaseUCom dim) :
    FormalRV.Resource.countMagicT (oneTCompiler.compile u) = 1 := rfl

/-- ⚠⚠ **THE STRUCTURAL CONTRACT IS SEMANTICALLY BLIND — proved, not asserted.**
`oneTCompiler` maps ANY two circuits, of ANY two widths, to the SAME `PPMProg`, yet discharges
`compile_wf` and `compile_tOnly` in full.  So `ppmAll_tOnly` and clauses 3–4 of the capstone
assert well-formedness and T-only magic and NOTHING about the `PPMProg` implementing the
rotations.  Do not read them as "the exact QFT has been compiled to PPM". -/
theorem oneTCompiler_is_semantically_blind {d₁ d₂ : Nat} (u₁ : BaseUCom d₁) (u₂ : BaseUCom d₂) :
    oneTCompiler.compile u₁ = oneTCompiler.compile u₂ := rfl

/-- The depth-4 target: `π/16` about `Z` on wire 0 — the FIRST rotation the existing IR cannot
name, and hence the first that must be bought. -/
def demoDeepTarget : RotN := ⟨false, ⟨4⟩, [⟨0, PKind.z⟩]⟩

theorem demoDeepTarget_theta : demoDeepTarget.theta = Real.pi / 16 := by
  show (if false = true then -(⟨4⟩ : RAngleN).val else (⟨4⟩ : RAngleN).val) = _
  norm_num [RAngleN.val]

theorem demoDeepTarget_is_deep : isDeep demoDeepTarget = true := by decide

/-- The target really is outside the four-angle IR — `AngleDepth.RAngleN_not_representable`, i.e.
`Prims.RAngle_representable_iff`, applied. -/
theorem demoDeepTarget_not_RAngle (a : RAngle) : a.val ≠ demoDeepTarget.angle.val :=
  RAngleN_not_representable (by decide) a

/-- **A REAL (if crude) realization bound**: the identity is within `1/2` of the `π/16` rotation,
at EVERY width.  Proved from §0's `norm_one_sub_rotOf_le` plus `Real.pi_le_four`, `Real.sin_le`
and `Real.one_sub_sq_div_two_le_cos` — no numerics beyond `π ≤ 4`.

⚠ This is a terrible synthesizer.  It is here to make the §4 instances honest and unconditional,
not to stand in for Ross–Selinger. -/
theorem identity_approximates_pi16 (n : Nat) :
    ‖(1 : Square n) - denote n demoDeepTarget‖ ≤ 1 / 2 := by
  have hpi0 : (0 : ℝ) < Real.pi := Real.pi_pos
  have hpi4 : Real.pi ≤ 4 := Real.pi_le_four
  set x : ℝ := Real.pi / 16 with hxdef
  have hx0 : 0 ≤ x := by rw [hxdef]; positivity
  have hxb : x ≤ 1 / 4 := by rw [hxdef]; linarith
  have hxpi : x ≤ Real.pi := by rw [hxdef]; linarith
  have hsnn : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx0 hxpi
  have hsle : Real.sin x ≤ x := Real.sin_le hx0
  have hcos : 1 - x ^ 2 / 2 ≤ Real.cos x := Real.one_sub_sq_div_two_le_cos
  have hb := norm_one_sub_rotOf_le demoDeepTarget.theta (axisMat n demoDeepTarget.axis)
    (norm_axisMat_le_one n demoDeepTarget.axis)
  rw [denote_def]
  refine le_trans hb ?_
  rw [demoDeepTarget_theta, ← hxdef, abs_of_nonneg hsnn]
  nlinarith [hx0, hxb, hsle, hcos]

/-- **★★ A NON-DEGENERATE PRICE, AT A GENUINELY DEEP RUNG, WITH NO HYPOTHESES.**

Depth 4 (NOT a rung the four-angle IR already has), `eps = 1/2 < 1` (NOT the trivial accuracy that
`no_free_lunch` permits for free), `tcount = 1 > 0` (NOT the free lunch).  So every theorem in
§2/§3 applies to a non-empty class of instances.

⚠ The compiler is `oneTCompiler`, which by `oneTCompiler_is_semantically_blind` implements
nothing, and the realizer is the identity.  This proves SATISFIABILITY of the priced fields at a
deep target; it does not exhibit a real synthesizer. -/
theorem synthesisPrice_at_depth_four :
    ∃ P : SynthesisPrice oneTCompiler 1,
      P.target = demoDeepTarget ∧ 4 ≤ P.target.angle.exp ∧ P.eps = 1 / 2 ∧ P.tcount = 1 ∧
        isDeep P.target = true := by
  refine ⟨{ target := demoDeepTarget
          , target_fits := by decide
          , synth := BaseUCom.SKIP
          , synth_wt := FormalRV.Descent.UnitaryNorm.skip_wellTyped (by norm_num)
          , synth_cliffordT := FormalRV.Framework.AQFTCompile.skip_isCliffordT
          , eps := 1 / 2
          , eps_pos := by norm_num
          , synth_accurate := by
              rw [uc_eval_SKIP_eq_one (by norm_num)]
              exact identity_approximates_pi16 1
          , tcount := 1
          , tcount_floor := by norm_num
          , tcount_le_ppm_magic := le_of_eq (oneTCompiler_magicT _).symm },
    rfl, by decide, rfl, rfl, demoDeepTarget_is_deep⟩

/-- **ANCILLA-ASSISTED SYNTHESIS IS ALLOWED, NON-VACUOUSLY.**  A price at width `2` for a
width-`1` target: the realizer may act on the spare wire, and the accuracy field — which compares
FULL-WIDTH operators — is what forces that wire to come back clean. -/
theorem synthesisPrice_with_ancilla :
    ∃ P : SynthesisPrice oneTCompiler 2,
      P.target = demoDeepTarget ∧ P.target.width = 1 ∧ P.target.width < 2 ∧ P.eps = 1 / 2 := by
  refine ⟨{ target := demoDeepTarget
          , target_fits := by decide
          , synth := BaseUCom.SKIP
          , synth_wt := FormalRV.Descent.UnitaryNorm.skip_wellTyped (by norm_num)
          , synth_cliffordT := FormalRV.Framework.AQFTCompile.skip_isCliffordT
          , eps := 1 / 2
          , eps_pos := by norm_num
          , synth_accurate := by
              rw [uc_eval_SKIP_eq_one (by norm_num)]
              exact identity_approximates_pi16 2
          , tcount := 1
          , tcount_floor := by norm_num
          , tcount_le_ppm_magic := le_of_eq (oneTCompiler_magicT _).symm },
    rfl, by decide, by decide, rfl⟩

/-- **★★ THE CAPSTONE HOLDS OF A REAL, NON-EMPTY, ALL-DEEP LADDER — UNCONDITIONALLY.**  Every
hypothesis of `exact_rotation_ladder_price` is jointly satisfiable at `eps = 1/2` on a one-rung
ladder whose single rung genuinely needs synthesis.  Same `oneTCompiler` caveat as above. -/
theorem capstone_witness_unconditional :
    ∃ L : List (SynthesisPrice oneTCompiler 1),
      L.length = 1
      ∧ ‖synthProd L - denoteSeq 1 (L.map (fun P => P.target))‖ ≤ (L.length : ℝ) * (1 / 2)
      ∧ totalTCount L = 1
      ∧ totalTCount L ≤ FormalRV.Resource.countMagicT (ppmAll L)
      ∧ FormalRV.Resource.countMagicCCZ (ppmAll L) = 0
      ∧ (∀ P ∈ L, 4 ≤ P.target.angle.exp) := by
  obtain ⟨P, -, hdeep, heps, htc, -⟩ := synthesisPrice_at_depth_four
  obtain ⟨h1, -, h3, h4, -⟩ :=
    exact_rotation_ladder_price [P] (1 / 2)
      (by intro Q hQ; rw [List.mem_singleton.1 hQ, heps])
  exact ⟨[P], rfl, h1, by simp [totalTCount, htc], h3, h4,
    by intro Q hQ; rw [List.mem_singleton.1 hQ]; exact hdeep⟩

/-! ### §4.1 Decidable guards, with adjacent-band negative controls.

Per the repo's guard discipline: a band assertion is worthless without the negative control on the
adjacent band, and worthless again if its oracle restates its own input.  `isDeep` is tied to the
real-valued statement by `isDeep_iff` / `not_isDeep_iff` above; here the boundary is exercised on
BOTH sides at adjacent depths (3 vs 4), and the whole rung profile of an 8-wire ladder is pinned
rather than only its count. -/

private def zAt (q : Nat) : PauliProduct := [⟨q, PKind.z⟩]

#guard isDeep ⟨false, ⟨3⟩, zAt 0⟩ == false
#guard isDeep ⟨false, ⟨4⟩, zAt 0⟩ == true
#guard deepCount demoLow == 0
#guard deepCount demoHigh == 1
#guard deepCount (demoLow ++ demoHigh) == 1
#guard (iqftRungRots 8 zAt).length == 7
#guard deepCount (iqftRungRots 8 zAt) == 6
#guard deepCount (iqftRungRots 3 zAt) == 1
#guard deepCount (iqftRungRots 2 zAt) == 0
#guard (iqftRungRots 8 zAt).map (fun r => r.angle.exp) == [3, 4, 5, 6, 7, 8, 9]
#guard (iqftRungRots 8 zAt).map isDeep == [false, true, true, true, true, true, true]

/-- The guarded boundary as a kernel-decided proposition, with the negative control (`m = 2`: one
rung, zero priced) beside the positive one (`m = 8`: seven rungs, six priced). -/
theorem depthPrice_boundary_witness :
    isDeep ⟨false, ⟨3⟩, zAt 0⟩ = false
    ∧ isDeep ⟨false, ⟨4⟩, zAt 0⟩ = true
    ∧ (iqftRungRots 8 zAt).length = 7
    ∧ deepCount (iqftRungRots 8 zAt) = 6
    ∧ deepCount (iqftRungRots 2 zAt) = 0 := by decide

/-- The same boundary at the REAL-VALUED level, so the witness is not merely syntactic. -/
theorem depthPrice_boundary_witness_val :
    (∃ a : RAngle, a.val = (⟨3⟩ : RAngleN).val)
    ∧ (∀ a : RAngle, a.val ≠ (⟨4⟩ : RAngleN).val)
    ∧ 0 < (⟨4⟩ : RAngleN).val := by
  refine ⟨(RAngleN_representable_iff ⟨3⟩).mpr (by decide), ?_, RAngleN.val_pos _⟩
  exact fun a => RAngleN_not_representable (by decide) a

/-! ## §5. Axiom-cleanliness gates. -/

#verify_clean FormalRV.Descent.DepthPrice.kroneckerMap_conjTranspose
#verify_clean FormalRV.Descent.DepthPrice.opsMat_conjTranspose
#verify_clean FormalRV.Descent.DepthPrice.axisMat_conjTranspose
#verify_clean FormalRV.Descent.DepthPrice.rotOf_conjTranspose
#verify_clean FormalRV.Descent.DepthPrice.rotOf_unitary
#verify_clean FormalRV.Descent.DepthPrice.norm_rotOf_le_one
#verify_clean FormalRV.Descent.DepthPrice.norm_axisMat_le_one
#verify_clean FormalRV.Descent.DepthPrice.norm_denote_le_one
#verify_clean FormalRV.Descent.DepthPrice.norm_one_sub_rotOf_le
#verify_clean FormalRV.Descent.DepthPrice.free_iff_depth_le_three
#verify_clean FormalRV.Descent.DepthPrice.priced_iff_depth_ge_four
#verify_clean FormalRV.Descent.DepthPrice.depth_dichotomy
#verify_clean FormalRV.Descent.DepthPrice.isDeep_iff
#verify_clean FormalRV.Descent.DepthPrice.not_isDeep_iff
#verify_clean FormalRV.Descent.DepthPrice.deepCount_reverse
#verify_clean FormalRV.Descent.DepthPrice.deepCount_le_length
#verify_clean FormalRV.Descent.DepthPrice.depth_three_is_a_T
#verify_clean FormalRV.Descent.DepthPrice.rsFloor_antitone
#verify_clean FormalRV.Descent.DepthPrice.tcount_floor_iff_rsFloor
#verify_clean FormalRV.Descent.DepthPrice.SynthesisPrice.tcount_ge_rsFloor
#verify_clean FormalRV.Descent.DepthPrice.SynthesisPrice.no_free_lunch
#verify_clean FormalRV.Descent.DepthPrice.SynthesisPrice.tcount_gt_of_eps_lt
#verify_clean FormalRV.Descent.DepthPrice.SynthesisPrice.round1_absurd_instance_excluded
#verify_clean FormalRV.Descent.DepthPrice.denoteSeq_eq_prod_reverse
#verify_clean FormalRV.Descent.DepthPrice.zip_map_norm_sum_le_countP
#verify_clean FormalRV.Descent.DepthPrice.mixed_realization_error_le
#verify_clean FormalRV.Descent.DepthPrice.totalTCount_le_ppmAll_magicT
#verify_clean FormalRV.Descent.DepthPrice.ppmAll_tOnly
#verify_clean FormalRV.Descent.DepthPrice.priced_ladder_error_le
#verify_clean FormalRV.Descent.DepthPrice.exact_rotation_ladder_price
#verify_clean FormalRV.Descent.DepthPrice.length_mul_rsFloor_le_totalTCount
#verify_clean FormalRV.Descent.DepthPrice.deepCount_cons
#verify_clean FormalRV.Descent.DepthPrice.isDeep_rungRot
#verify_clean FormalRV.Descent.DepthPrice.deepCount_rungRots_of_two_le
#verify_clean FormalRV.Descent.DepthPrice.deepCount_iqftRungRots
#verify_clean FormalRV.Descent.DepthPrice.oneTCompiler_magicT
#verify_clean FormalRV.Descent.DepthPrice.oneTCompiler_is_semantically_blind
#verify_clean FormalRV.Descent.DepthPrice.demoDeepTarget_theta
#verify_clean FormalRV.Descent.DepthPrice.demoDeepTarget_is_deep
#verify_clean FormalRV.Descent.DepthPrice.demoDeepTarget_not_RAngle
#verify_clean FormalRV.Descent.DepthPrice.identity_approximates_pi16
#verify_clean FormalRV.Descent.DepthPrice.synthesisPrice_at_depth_four
#verify_clean FormalRV.Descent.DepthPrice.synthesisPrice_with_ancilla
#verify_clean FormalRV.Descent.DepthPrice.capstone_witness_unconditional
#verify_clean FormalRV.Descent.DepthPrice.depthPrice_boundary_witness
#verify_clean FormalRV.Descent.DepthPrice.depthPrice_boundary_witness_val

end FormalRV.Descent.DepthPrice
